use super::*;
use crate::smt2_parser::{
    self as smt,
    proof_synth::{Query, Term},
};

type Object = BTreeMap<String, Json>;

fn required<'a>(m: &'a Object, k: &str) -> Result<&'a Json, String> {
    m.get(k).ok_or_else(|| format!("missing '{k}'"))
}

fn flag(m: &Object, k: &str, default: bool) -> Result<bool, String> {
    Ok(m.get(k).map(Json::as_bool).transpose()?.unwrap_or(default))
}

fn terms(m: &Object, k: &str) -> Result<Vec<Term>, String> {
    let mut ids = std::collections::HashSet::new();
    required(m, k)?
        .as_array()?
        .iter()
        .map(|entry| {
            let o = entry.as_obj()?;
            let id = required(o, "id")?.as_str()?;
            if id.is_empty() || !ids.insert(id) {
                return Err(format!("empty or duplicate id '{id}'"));
            }
            Ok(Term {
                id: id.into(),
                smt2: required(o, "smt2")?.as_str()?.into(),
                width: o
                    .get("width")
                    .map(Json::as_u64)
                    .transpose()?
                    .map(|x| x as usize),
            })
        })
        .collect()
}

fn strings(s: impl IntoIterator<Item = String>) -> Json {
    Json::Array(s.into_iter().map(Json::Str).collect())
}

pub(super) fn handle(
    cmd: &str,
    m: &Object,
    framing: CertFraming,
    blobs: &mut Vec<BinaryBlob>,
) -> Result<Json, String> {
    let start = Instant::now();
    let ms = m
        .get("timeout_ms")
        .map(Json::as_u64)
        .transpose()?
        .unwrap_or(15_000);
    let (emit, mut budget) = parse_emit_cert_opts(m)?;
    let base = required(
        m,
        if cmd == "craig_interpolate" {
            "decls_smt2"
        } else {
            "smt2_base"
        },
    )?
    .as_str()?;
    let query = match cmd {
        "craig_interpolate" => Query::Craig {
            a: required(m, "a_smt2")?.as_str()?.into(),
            b: required(m, "b_smt2")?.as_str()?.into(),
            shared: required(m, "shared_vars")?
                .as_array()?
                .iter()
                .map(|s| s.as_str().map(str::to_owned))
                .collect::<Result<_, _>>()?,
        },
        "extract_mus_mcs" => {
            let mode = m
                .get("mode")
                .map(Json::as_str)
                .transpose()?
                .unwrap_or("both");
            if !matches!(mode, "mus" | "mcs" | "both") {
                return Err("mode must be mus, mcs or both".into());
            }
            let exclusions = m.contains_key("relax_guards");
            if exclusions
                && m.get("assumptions")
                    .is_some_and(|a| !a.as_array().is_ok_and(|v| v.is_empty()))
            {
                return Err("supply either assumptions or relax_guards".into());
            }
            Query::Subsets {
                terms: terms(
                    m,
                    if exclusions {
                        "relax_guards"
                    } else {
                        "assumptions"
                    },
                )?,
                goal: m
                    .get("goal_smt2")
                    .map(Json::as_str)
                    .transpose()?
                    .unwrap_or("true")
                    .into(),
                exclusions,
                mus: mode != "mcs",
                mcs: mode != "mus",
                limit: m.get("max_mcs").map(Json::as_u64).transpose()?.unwrap_or(4) as usize,
            }
        }
        _ => Query::Backbone {
            terms: terms(m, "terms")?,
            bits: flag(m, "probe_bits", true)?,
            equiv: flag(m, "probe_equiv", true)?,
        },
    };
    let r = smt::proof_synth::analyze(base, query, ms)?;
    let mut out = Object::from([
        ("ok".into(), Json::Bool(true)),
        ("status".into(), Json::Str(r.status.into())),
        ("sat_queries".into(), Json::Int(r.queries as i128)),
    ]);
    if let Some(i) = r.interpolant {
        out.insert("interpolant_smt2".into(), Json::Str(i));
    }
    if let Some(model) = r.model {
        out.insert("counterexample".into(), model_json(model));
    }
    if let Some(reason) = r.reason {
        out.insert("reason".into(), Json::Str(reason));
    }
    if let Some(mus) = r.mus {
        out.insert("mus_ids".into(), strings(mus));
    }
    if let Some(sets) = r.corrections {
        out.insert(
            "mcs_sets".into(),
            Json::Array(sets.into_iter().map(strings).collect()),
        );
    }
    if let Some(masks) = r.masks {
        out.insert(
            "backbone".into(),
            Json::Array(
                masks
                    .into_iter()
                    .map(|mask| {
                        Json::Object(Object::from([
                            ("id".into(), Json::Str(mask.id)),
                            ("known_zero_mask".into(), Json::Str(mask.zero)),
                            ("known_one_mask".into(), Json::Str(mask.one)),
                        ]))
                    })
                    .collect(),
            ),
        );
        out.insert(
            "equiv_pairs".into(),
            Json::Array(r.pairs.into_iter().map(strings).collect()),
        );
    }
    if emit {
        let mut overall = "certified".to_string();
        if r.claims.is_empty() {
            overall = "not_applicable".into();
        }
        for (role, formula) in r.claims {
            let ob = match remaining_ms_from_start(start, ms) {
                None => smt::ObligationCert::timeout(),
                Some(_) if budget == 0 => {
                    smt::ObligationCert::budget_exceeded("combined certificate limit reached")
                }
                Some(left) => smt::certify_refutation(base, &formula, left, budget)?,
            };
            let mut fields = Object::new();
            let evbd = match role {
                "mcs_cert" => "mcs_evbd",
                "cert_a" => "evbd_a",
                "cert_b" => "evbd_b",
                _ => "obligation_evbd",
            };
            insert_obligation_cert_fields_with_blobs(
                &mut fields,
                ob,
                role,
                evbd,
                (framing != CertFraming::Base64).then_some(&mut *blobs),
            );
            fields.insert("obligation_smt2".into(), Json::Str(formula));
            if let Some(Json::Int(size)) = fields.get("cert_bytes") {
                budget = budget.saturating_sub(*size as usize);
            }
            if fields["cert_status"].as_str()? != "certified" {
                overall = fields["cert_status"].as_str()?.into();
            }
            if role == "cert" {
                out.extend(fields);
            } else {
                out.insert(role.into(), Json::Object(fields));
            }
        }
        out.insert("cert_status".into(), Json::Str(overall));
    }
    out.insert(
        "elapsed_ms".into(),
        Json::Float(start.elapsed().as_secs_f64() * 1000.),
    );
    Ok(Json::Object(out))
}

pub(super) fn model_json(model: BTreeMap<String, smt::ModelVal>) -> Json {
    Json::Object(
        model
            .into_iter()
            .map(|(k, v)| {
                (
                    k,
                    match v {
                        smt::ModelVal::Bool(b) => Json::Bool(b),
                        smt::ModelVal::BvHex(s) => Json::Str(s),
                    },
                )
            })
            .collect(),
    )
}
