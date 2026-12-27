"""Linux transport checks. Python's socket.recvmsg avoids any new Rust FFI."""
import base64
import contextlib
import hashlib
import json
import os
import socket
import struct
import subprocess
import sys
import zlib

SOLVER, CHECKER = sys.argv[1:3]


def send(proc, data):
    proc.stdin.write(data)
    proc.stdin.flush()
    reply = proc.stdout.readline()
    assert reply, "unexpected server EOF"
    return reply


def verify(checker, slab, proof):
    header = f"V {len(slab)} {len(proof)}\n".encode()
    return json.loads(send(checker, header + slab + proof))


def request(server, sock, mode, query):
    raw = json.dumps(dict(query, req_id=37, emit_cert=True, cert_framing=mode))
    line = send(server, raw.encode() + b"\n")
    blobs = []
    if mode == "binary":
        assert line.startswith(b"R "), line
        size, count, *lengths = map(int, line.split()[1:])
        assert count == len(lengths)
        reply = json.loads(server.stdout.read(size))
        blobs = [server.stdout.read(n) for n in lengths]
    else:
        reply = json.loads(line)
        if mode == "memfd":
            assert reply.get("memfd_sent"), reply
            msg, fds, flags, _ = sock.recvmsg(16, socket.CMSG_SPACE(4))
            assert not flags and len(fds) == 1
            magic, rid, size = struct.unpack("<4sIQ", msg)
            assert (magic, rid) == (b"ECRT", 37)
            level, kind, data = fds[0]
            assert (level, kind) == (socket.SOL_SOCKET, socket.SCM_RIGHTS)
            fd, = struct.unpack("i", data)
            try:
                assert os.fstat(fd).st_size == size
                blobs = [os.pread(fd, b["bytes"], b["offset"]) for b in reply["binary_blobs"]]
                assert sum(map(len, blobs)) == size
            finally:
                os.close(fd)
    assert reply["ok"] and reply["cert_status"] == "certified", reply
    if mode != "base64":
        assert reply["cert_framing"] == mode
    return reply, blobs


def unpack(fields, blobs):
    if blobs:
        slab = blobs[fields["obligation_evbd_blob_index"]]
        proof = blobs[fields["cert_blob_index"]]
    else:
        slab = base64.b64decode(fields["obligation_evbd_b64"], validate=True)
        proof = base64.b64decode(fields["cert_b64"], validate=True)
    assert len(proof) == fields["cert_bytes"]
    assert len(slab) == fields["obligation_evbd_bytes"]
    assert hashlib.sha256(proof).hexdigest() == fields["cert_sha256"]
    assert hashlib.sha256(slab).hexdigest() == fields["obligation_evbd_sha256"]
    assert proof[32:64] == hashlib.sha256(slab).digest()
    return slab, proof


def corrupt(slab, case):
    """Make the claimed theorem false while keeping a well-formed EVBD."""
    s = bytearray(slab)
    n, nargs, _, nroots = struct.unpack_from("<IIII", s, 8)
    arena = 48 + 12 * n
    last, = struct.unpack_from("<I", s, arena + 4 * (nargs + nroots - 1))

    def node(i):
        return struct.unpack_from("<BBHII", s, 48 + 12 * i)

    def child(i, which, value):
        struct.pack_into("<I", s, 48 + 12 * i + 4 + 4 * which, value)

    op, _, _, a, b = node(last)
    if case in ("cert_a", "cert_b"):
        # A and A (I := false), B and B (I := true), respectively.
        assert op == 8
        if case == "cert_a":
            child(last, 1, a)
        else:
            child(last, 0, b)
    elif case == "mus":
        # Drop the negative literal from x and (not x).
        assert op == 8 and node(b)[0] == 8
        child(b, 1, node(b)[3])
    elif case == "mcs":
        # Omit a restoration, leaving one satisfiable retained subset.
        assert op == 8 and node(b)[0] == 9
        first = node(b)[3]
        assert node(first)[0] == 8
        child(first, 1, node(first)[3])
    elif case == "lower_bound":
        # Relax cost < 3 to cost <= 3, admitting the actual winner.
        [bound] = [i for i in range(n) if node(i)[0] == 33]
        s[48 + 12 * bound] = 34
    elif case == "backbone":
        # Change the claimed masked result from zero to 0xf0.
        assert op == 11 and node(a)[0] == 5
        mask = node(node(a)[3])[4]
        assert node(mask)[3] == 0xf0
        child(a, 1, mask)
    elif case == "split":
        # Change only the true arm of the sketch ITE, leaving the spec intact.
        assert op == 6 and node(a)[0] == 7 and a != b
        offset = arena + node(a)[3] * 4
        _, yes, no = struct.unpack_from("<III", s, offset)
        assert yes != no
        struct.pack_into("<I", s, offset + 4, no)
    elif case == "cost":
        # Substitute opcode 3 (invalid) for the optimal opcode 2.
        assert node(0)[0] == 3 and node(0)[3] == 2
        child(0, 0, 3)
    else:
        raise AssertionError(case)
    if s[6] & 4:
        struct.pack_into("<I", s, 36, zlib.crc32(s[48:]))
    return bytes(s)


def check_mutant(server, checker, case, slab, proof):
    bad = corrupt(slab, case)
    req = dict(cmd="solve_bindag", evbd_b64=base64.b64encode(bad).decode())
    result = json.loads(send(server, json.dumps(req).encode() + b"\n"))
    assert result.get("status") == "sat", (case, result)
    # Rebind SHA-256 too, so rejecting a stale digest alone cannot pass.
    rebound = proof[:32] + hashlib.sha256(bad).digest() + proof[64:]
    rejected = verify(checker, bad, rebound)
    assert rejected["verified"] is False, (case, rejected)
    print(case, "SAT mutant rejected", rejected.get("error"))


BV = "(declare-const x (_ BitVec 8))"
MUS = dict(op="extract_mus_mcs", smt2_base="(declare-const x Bool)",
           assumptions=[dict(id="x", smt2="x"), dict(id="nx", smt2="(not x)"),
                        dict(id="other", smt2="true")])
MASK = dict(op="extract_backbone_equiv", smt2_base=BV + "(assert (bvule x #x0f))",
            terms=[dict(id="x", width=8, smt2="x")])
CRAIG = dict(op="craig_interpolate",
             decls_smt2="(declare-const x Bool)(declare-const u Bool)(declare-const v Bool)",
             a_smt2="(and (or x u) (or x (not u)))",
             b_smt2="(and (not x) v)", shared_vars=["x"])
COST = dict(op="cegis_synth", params=[["op", 2]], inputs=[["x", 8]],
            sketch_smt2="(ite (= op #b11) #x00 x)", spec_smt2="x",
            op_costs=[9, 5, 3, 1], optimize_cost=True)
SPLIT = dict(op="cegis_synth", params=[["k", 8]], inputs=[["x", 8]],
             sketch_smt2="k", spec_smt2="(ite (bvslt x #x00) #x17 #x01)",
             allow_branchless_split=True, split_predicates=["(bvslt x #x00)"])
CASES = [("mus", MUS), ("backbone", MASK), ("craig", CRAIG), ("cost", COST),
         ("split", SPLIT), ("partial", dict(COST, max_rounds=1)),
         ("equiv", dict(MASK, terms=MASK["terms"] + [dict(id="y", smt2="(bvand x #x0f)")])),
         ("guard", dict(op="extract_mus_mcs", smt2_base=BV, mode="mcs",
                        goal_smt2="(bvult x #x04)", relax_guards=[
                            dict(id="small", smt2="(bvule x #x03)"),
                            dict(id="even", smt2="(= ((_ extract 0 0) x) #b0)"),
                            dict(id="odd", smt2="(= ((_ extract 0 0) x) #b1)")])),
         ("word", dict(CRAIG, decls_smt2=BV + "(declare-const y (_ BitVec 8))",
                       a_smt2="(= x (bvadd y #x01))", b_smt2="(distinct x (bvadd #x01 y))",
                       shared_vars=["x", "y"])),
         ("nullary", dict(op="cegis_synth", params=[["p", 0], ["q", 0]],
                          spec_smt2="(or p q)", candidate_costs={"p": 4, "q": 6},
                          optimize_cost=True)),
         ("joint", dict(SPLIT, split_predicates=["(= x #x00)", "(bvslt x #x00)"],
                        param_constraints_smt2="(distinct k #x00)", optimize_cost=True,
                        candidate_costs={"k": {"23": 2, "1": 3}}))]


def process(stack, *args, fds=()):
    p = stack.enter_context(subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            pass_fds=fds))
    stack.callback(p.stdin.close)
    return p


def run(mode):
    with contextlib.ExitStack() as stack:
        checker = process(stack, CHECKER, "--serve")
        sock, child = socket.socketpair()
        stack.callback(child.close)
        sock.settimeout(10)
        args = ["--serve" if mode == "base64" else "--serve-bin", "--threads", "1"]
        if mode == "memfd":
            args += ["--sock-fd", str(child.fileno())]
        server = process(stack, SOLVER, *args, fds=(child.fileno(),))
        child.close()
        stack.callback(sock.close)
        count = 0
        for case, query in CASES:
            r, blobs = request(server, sock, mode, query)
            if case == "mus":
                assert r["mus_ids"] == ["x", "nx"] and sorted(r["mcs_sets"]) == [["nx"], ["x"]]
            elif case == "guard":
                assert sorted(r["mcs_sets"]) == [["even", "odd"], ["small"]]
            elif case == "backbone":
                assert r["backbone"][0]["known_zero_mask"] == "0xf0"
            elif case == "equiv":
                assert r["equiv_pairs"] == [["x", "y"]]
            elif case == "craig":
                assert r["interpolant_smt2"] == "x"
            elif case == "cost":
                assert r["optimal"] and r["cost"] == 3 and r["params"]["op"] == "0x2"
            elif case == "partial":
                assert r["status"] == "sat" and r["optimal"] is False
            elif case in ("split", "joint"):
                assert r["split"] == dict(cond_smt2="(bvslt x #x00)", params_true={"k": "0x17"},
                                          params_false={"k": "0x01"})
                if case == "joint":
                    assert r["cost"] == 5 and r["optimal"]
            claims = ([(k, r[k]) for k in ("cert_a", "cert_b")]
                      if case in ("craig", "word") else [(case, r)])
            if case in ("cost", "joint", "nullary"):
                assert r["optimality_inputs"]
                if case == "nullary":
                    assert r["cost"] == 4 and r["optimality_inputs"] == [[]]
                claims.append(("lower_bound", r["cert_optimal"]))
            if case == "mus":
                claims.append(("mcs", r["mcs_cert"]))
            assert not blobs or len(blobs) == len(claims) * 2
            for label, fields in claims:
                slab, proof = unpack(fields, blobs)
                reply = verify(checker, slab, proof)
                assert reply["verified"], (label, reply)
                count += 1
                if mode == "base64" and case in ("mus", "backbone", "craig", "cost", "split"):
                    check_mutant(server, checker, label, slab, proof)
        print(mode, count, "LRAT certificates verified")


run(sys.argv[3])
