"""Zero-dependency Python bridge for calling `pare-bv-sat --serve` from Pare.

Example:
    from pare_bv_sat import PareBvSatClient

    with PareBvSatClient("./target/release/pare-bv-sat", bitwuzla_py=sys.executable) as client:
        res = client.superoptimize(
            ["max", "dst", ["shr", ["sat_sub", "src", "k"], 3]],
            ["dst", "src", "k"],
            consensus=True,
        )
        print(res["best"], res["guards"], res["admission"])
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import Any


class PareBvSatError(RuntimeError):
    """Raised when pare-bv-sat returns an error or a soundness alarm."""


class PareBvSatClient:
    """Persistent client wrapping `pare-bv-sat --serve` (or `--serve-bin` for raw binary certs)."""

    def __init__(
        self,
        binary: str | os.PathLike[str] | None = None,
        *,
        bitwuzla_py: str | os.PathLike[str] | None = None,
        threads: int | None = None,
        serve_bin: bool = False,
    ) -> None:
        if binary is None:
            default = Path(__file__).resolve().parents[1] / "target/release/pare-bv-sat"
            binary = os.environ.get("PARE_BV_SAT_BIN", str(default))
        self._serve_bin = serve_bin
        cmd = [str(binary), "--serve-bin" if serve_bin else "--serve"]
        if threads is not None:
            cmd.extend(["--threads", str(threads)])
        if bitwuzla_py is not None:
            cmd.extend(["--bitwuzla", str(bitwuzla_py)])
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=not serve_bin,
            bufsize=0 if serve_bin else 1,
        )

    def __enter__(self) -> PareBvSatClient:
        return self

    def __exit__(self, *_exc: Any) -> None:
        self.close()

    def close(self) -> None:
        if self._proc.poll() is None:
            if self._proc.stdin is not None:
                self._proc.stdin.close()
            try:
                self._proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                self._proc.kill()
                self._proc.wait()

    @staticmethod
    def _read_exact(stream: Any, n: int) -> bytes:
        chunks: list[bytes] = []
        rem = n
        while rem > 0:
            chunk = stream.read(rem)
            if not chunk:
                raise PareBvSatError(f"unexpected EOF reading {n}-byte binary frame ({rem} remaining)")
            chunks.append(chunk)
            rem -= len(chunk)
        return b"".join(chunks)

    def _attach_binary_blobs(self, resp: dict[str, Any], blobs: list[bytes]) -> None:
        resp["_blobs"] = blobs
        if "cert_blob_index" in resp:
            resp["cert_bytes_raw"] = blobs[int(resp["cert_blob_index"])]
        if "obligation_evbd_blob_index" in resp:
            resp["obligation_evbd_bytes_raw"] = blobs[int(resp["obligation_evbd_blob_index"])]
        certs = resp.get("certs")
        if isinstance(certs, dict):
            for ob in certs.values():
                if isinstance(ob, dict):
                    if "cert_blob_index" in ob:
                        ob["cert_bytes_raw"] = blobs[int(ob["cert_blob_index"])]
                    if "obligation_evbd_blob_index" in ob:
                        ob["obligation_evbd_bytes_raw"] = blobs[
                            int(ob["obligation_evbd_blob_index"])
                        ]

    def call(self, payload: dict[str, Any]) -> dict[str, Any]:
        assert self._proc.stdin is not None and self._proc.stdout is not None
        encoded = json.dumps(payload, separators=(",", ":")) + "\n"
        if self._serve_bin:
            self._proc.stdin.write(encoded.encode("utf-8"))
            self._proc.stdin.flush()
            header = self._proc.stdout.readline()
            if not header:
                stderr = self._proc.stderr.read().decode("utf-8", "replace") if self._proc.stderr else ""
                raise PareBvSatError(f"pare-bv-sat exited unexpectedly: {stderr.strip()}")
            if header.startswith(b"R "):
                parts = header.decode("ascii").strip().split()
                json_len = int(parts[1])
                n_blobs = int(parts[2])
                blob_lens = [int(x) for x in parts[3 : 3 + n_blobs]]
                json_raw = self._read_exact(self._proc.stdout, json_len)
                blobs = [self._read_exact(self._proc.stdout, bl) for bl in blob_lens]
                resp = json.loads(json_raw.decode("utf-8"))
                self._attach_binary_blobs(resp, blobs)
            else:
                resp = json.loads(header.decode("utf-8"))
        else:
            self._proc.stdin.write(encoded)
            self._proc.stdin.flush()
            line = self._proc.stdout.readline()
            if not line:
                stderr = self._proc.stderr.read() if self._proc.stderr else ""
                raise PareBvSatError(f"pare-bv-sat exited unexpectedly: {stderr.strip()}")
            resp = json.loads(line)
        if not resp.get("ok", False):
            raise PareBvSatError(resp.get("error", "unknown pare-bv-sat error"))
        if resp.get("status") == "soundness_alarm":
            raise PareBvSatError(
                f"SOUNDNESS ALARM (culprit={resp.get('culprit')}):\n{resp.get('smt2', '')}"
            )
        return resp

    def ping(self) -> dict[str, Any]:
        return self.call({"cmd": "ping"})

    def classify(self, orig: Any, cand: Any, *, width: int = 32) -> dict[str, Any]:
        return self.call({"cmd": "classify", "orig": orig, "cand": cand, "width": width})

    def export_smt2(
        self, orig: Any, cand: Any, *, guard: dict[str, Any] | None = None, width: int = 32
    ) -> dict[str, Any]:
        return self.call(
            {"cmd": "export_smt2", "orig": orig, "cand": cand, "guard": guard, "width": width}
        )

    def prove_equiv(
        self,
        orig: Any,
        cand: Any,
        *,
        guard: dict[str, Any] | None = None,
        width: int = 32,
        drat: bool = False,
        consensus: bool = False,
        emit_smt2: bool = False,
        timeout_ms: int = 5000,
    ) -> dict[str, Any]:
        return self.call(
            {
                "cmd": "prove_equiv",
                "orig": orig,
                "cand": cand,
                "guard": guard,
                "width": width,
                "drat": drat,
                "consensus": consensus,
                "emit_smt2": emit_smt2,
                "timeout_ms": timeout_ms,
            }
        )

    def superoptimize(
        self,
        expr: Any,
        roles: list[str],
        *,
        cegis_rounds: int = 4,
        drat: bool = False,
        consensus: bool = False,
        timeout_ms: int = 5000,
    ) -> dict[str, Any]:
        return self.call(
            {
                "cmd": "superoptimize",
                "expr": expr,
                "roles": roles,
                "cegis_rounds": cegis_rounds,
                "drat": drat,
                "consensus": consensus,
                "timeout_ms": timeout_ms,
            }
        )

    def discover_fold(self, step: Any, *, drat: bool = False) -> dict[str, Any]:
        return self.call({"cmd": "discover_fold", "step": step, "drat": drat})

    def steady_input(
        self, step: Any, *, init: int | None = None, stop: str | int | None = None
    ) -> list[int] | None:
        return self.call({"cmd": "steady_input", "step": step, "init": init, "stop": stop})[
            "witness"
        ]

    def solve_smt2(
        self,
        smt2: str,
        *,
        timeout_ms: int = 15_000,
        produce_model: bool = True,
        fraig: bool = True,
        emit_cuts: bool = False,
        max_threads: int | None = None,
        coalesce_lane_group: int | None = None,
        coalesce_max_steps: int | None = None,
        hard_max_cut_steps: int | None = None,
        max_cut_plan_bytes: int | None = None,
    ) -> dict[str, Any]:
        req: dict[str, Any] = {
            "cmd": "solve_smt2",
            "smt2": smt2,
            "timeout_ms": timeout_ms,
            "produce_model": produce_model,
            "fraig": fraig,
            "emit_cuts": emit_cuts,
        }
        if max_threads is not None:
            req["max_threads"] = max_threads
        if coalesce_lane_group is not None:
            req["coalesce_lane_group"] = coalesce_lane_group
        if coalesce_max_steps is not None:
            req["coalesce_max_steps"] = coalesce_max_steps
        if hard_max_cut_steps is not None:
            req["hard_max_cut_steps"] = hard_max_cut_steps
        if max_cut_plan_bytes is not None:
            req["max_cut_plan_bytes"] = max_cut_plan_bytes
        return self.call(req)

    def session_open(self, base_smt2: str = "") -> int:
        """Open a persistent incremental SMT-LIB2 session preloaded with `base_smt2`."""
        return int(self.call({"cmd": "session_open", "smt2": base_smt2})["session_id"])

    def session_exec(
        self,
        session_id: int,
        smt2: str,
        *,
        timeout_ms: int = 5_000,
        produce_model: bool = False,
    ) -> dict[str, Any]:
        return self.call(
            {
                "cmd": "session_exec",
                "session_id": session_id,
                "smt2": smt2,
                "timeout_ms": timeout_ms,
                "produce_model": produce_model,
            }
        )

    def session_batch(
        self,
        session_id: int,
        queries: list[str],
        *,
        timeout_ms: int = 5_000,
        produce_model: bool = False,
    ) -> dict[str, Any]:
        """Run a batch of push/assert/check-sat/pop queries on one shared base DAG."""
        return self.call(
            {
                "cmd": "session_batch",
                "session_id": session_id,
                "queries": queries,
                "timeout_ms": timeout_ms,
                "produce_model": produce_model,
            }
        )

    def session_close(self, session_id: int) -> None:
        self.call({"cmd": "session_close", "session_id": session_id})

    def check_assumptions(
        self,
        smt2: str,
        queries: list[str],
        *,
        timeout_ms: int = 5_000,
        produce_model: bool = False,
    ) -> dict[str, Any]:
        """Parse one shared QF_BV/QF_AUFBV base contract and check a batch of candidate assumptions."""
        return self.call(
            {
                "cmd": "check_assumptions",
                "smt2": smt2,
                "queries": queries,
                "timeout_ms": timeout_ms,
                "produce_model": produce_model,
            }
        )

    def abduce_guard(
        self,
        smt2: str,
        bad: str,
        var: str,
        *,
        mode: str = "ule",
        var2: str | None = None,
        timeout_ms: int = 5_000,
        emit_cert: bool = False,
        cert_max_bytes: int | None = None,
        cert_framing: str | None = None,
    ) -> dict[str, Any]:
        """Find a sound guard with at least one feasible entry state."""
        req: dict[str, Any] = dict(
            cmd="abduce_guard", smt2=smt2, bad=bad, var=var, mode=mode, timeout_ms=timeout_ms
        )
        if var2 is not None:
            req["var2"] = var2
        if emit_cert:
            req["emit_cert"] = True
        if cert_max_bytes is not None:
            req["cert_max_bytes"] = int(cert_max_bytes)
        if cert_framing is not None:
            req["cert_framing"] = cert_framing
        return self.call(req)

    def abduce_invariant(
        self,
        base_smt2: str = "",
        *,
        init_smt2: str,
        step_smt2: str,
        bad_smt2: str,
        phi_vars: list[dict[str, Any] | tuple[str, str, int]],
        exit_smt2: str = "",
        candidate_preds: list[str] | None = None,
        timeout_ms: int = 5_000,
        emit_cert: bool = False,
        cert_max_bytes: int | None = None,
        cert_framing: str | None = None,
    ) -> dict[str, Any]:
        """Prove a loop invariant. A failed search does not imply unsafety."""
        req: dict[str, Any] = {
            "cmd": "abduce_invariant",
            "base_smt2": base_smt2,
            "init_smt2": init_smt2,
            "step_smt2": step_smt2,
            "exit_smt2": exit_smt2,
            "bad_smt2": bad_smt2,
            "phi_vars": phi_vars,
            "candidate_preds": candidate_preds or [],
            "timeout_ms": timeout_ms,
        }
        if emit_cert:
            req["emit_cert"] = True
        if cert_max_bytes is not None:
            req["cert_max_bytes"] = int(cert_max_bytes)
        if cert_framing is not None:
            req["cert_framing"] = cert_framing
        return self.call(req)

    def cegis_synth(
        self,
        params: list[dict[str, Any] | tuple[str, int]],
        inputs: list[dict[str, Any] | tuple[str, int]],
        spec_smt2: str,
        sketch_smt2: str = "",
        *,
        helpers_smt2: str = "",
        param_constraints_smt2: str = "",
        precond_smt2: str = "",
        seed_inputs: list[dict[str, Any]] | None = None,
        max_rounds: int = 64,
        timeout_ms: int = 15_000,
        max_threads: int | None = None,
        emit_cert: bool = False,
        cert_max_bytes: int | None = None,
        cert_framing: str | None = None,
    ) -> dict[str, Any]:
        """Run native in-process CEGIS parameter synthesis (`params` verified across all `inputs`)."""
        norm = lambda xs: [
            {"name": x[0], "width": int(x[1])} if isinstance(x, (tuple, list)) else x
            for x in xs
        ]
        req: dict[str, Any] = {
            "cmd": "cegis_synth",
            "params": norm(params),
            "inputs": norm(inputs),
            "spec_smt2": spec_smt2,
            "sketch_smt2": sketch_smt2,
            "helpers_smt2": helpers_smt2,
            "param_constraints_smt2": param_constraints_smt2,
            "precond_smt2": precond_smt2,
            "max_rounds": max_rounds,
            "timeout_ms": timeout_ms,
        }
        if seed_inputs is not None:
            req["seed_inputs"] = seed_inputs
        if max_threads is not None:
            req["max_threads"] = max_threads
        if emit_cert:
            req["emit_cert"] = True
        if cert_max_bytes is not None:
            req["cert_max_bytes"] = int(cert_max_bytes)
        if cert_framing is not None:
            req["cert_framing"] = cert_framing
        return self.call(req)
