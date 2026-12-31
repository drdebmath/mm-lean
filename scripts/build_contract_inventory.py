#!/usr/bin/env python3
"""Build a source-faithful, explicitly uncertified inventory of survey contracts."""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / "MobilityMatters" / "data" / "problems"
DATA = ROOT / "data" / "contract-inventory.json"
REPORT = ROOT / "verify" / "contract-inventory.md"
EXCLUDED = {"exploration-recolourable", "map-construction"}

# These axes alter what an algorithm can observe/do; they are capabilities, not
# predicates restricting the worlds. Classification is deliberately only a lead.
ENVIRONMENT_KEYS = {"scheduler", "faults", "frames", "dynamics", "activation", "movement"}
OBSERVATION_KEYS = {"multiplicity", "visibility", "opacity", "communication", "ids", "id"}
PROGRAM_KEYS = {"memory", "randomness", "knowledge"}
INSTANCE_KEYS = {"initial", "start", "topology", "legal", "configuration", "graph"}

def raw_file(path: Path):
    raw = path.read_bytes()
    return json.loads(raw), hashlib.sha256(raw).hexdigest()

def evidence(value, pointer, role, key_path=()):
    """Flatten strings/lists/objects to auditable atomic source evidence."""
    out = []
    if isinstance(value, dict):
        for k, v in value.items():
            out.extend(evidence(v, f"{pointer}/{k}", role, key_path + (str(k),)))
    elif isinstance(value, list):
        for i, v in enumerate(value):
            out.extend(evidence(v, f"{pointer}/{i}", role, key_path))
    elif value is not None:
        out.append({"role": role, "source_pointer": pointer, "axis_key_path": list(key_path), "raw_content": value,
                    "candidate_enforcement": "unknown", "classification_status": "UNREVIEWED"})
    return out

def candidate_classification(key_path, role):
    keys = {x.lower().replace("-", "_") for x in key_path}
    if keys & ENVIRONMENT_KEYS: return "environment"
    if keys & OBSERVATION_KEYS: return "observations"
    if "randomness" in keys: return "program+environment_stochastic_flag"
    if keys & PROGRAM_KEYS: return "program"
    if keys & INSTANCE_KEYS: return "instance"
    if role in {"goal", "measure"}:
        return role
    return "unknown"

def resolve_pointer(obj, pointer):
    cur = obj
    for part in pointer.lstrip("/").split("/"):
        part = part.replace("~1", "/").replace("~0", "~")
        cur = cur[int(part)] if isinstance(cur, list) else cur[part]
    return cur

def expected_records(problem):
    total = 0
    for v in problem.get("variants", []):
        total += len(v.get("results", []) or []) + len(v.get("lower_bounds", []) or []) + len(v.get("open", []) or [])
        opt = v.get("optimality")
        if isinstance(opt, dict): total += len(opt)
    return total

def build():
    records, hashes, problems, variants_meta = [], {}, {}, {}
    for path in sorted(SOURCE.glob("**/*.json"), key=lambda p: p.name):
        problem, digest = raw_file(path)
        pid = problem.get("id", path.stem)
        hashes[path.name] = digest
        problem_ref = path.name
        problems[problem_ref] = {k: problem[k] for k in (
            "id", "model", "name", "origin", "summary", "statement", "axes",
            "axis_order", "measures", "ignore_axes", "derived_from", "related", "notes") if k in problem}
        variants = problem.get("variants", [])
        if not isinstance(variants, list):
            continue
        for vi, variant in enumerate(variants):
            vid = variant.get("id", str(vi))
            base = f"/variants/{vi}"
            variant_ref = f"{path.name}#/variants/{vi}"
            base_conditions = evidence(variant.get("assumptions", {}), base+"/assumptions", "assumption")
            for c in base_conditions:
                c["candidate_enforcement"] = candidate_classification(c["axis_key_path"], c["role"])
            variants_meta[variant_ref] = {
                "problem_metadata_ref": problem_ref, "variant_pointer": base,
                "variant_id": vid, "title": variant.get("title"),
                "statement": variant.get("statement"), "summary": variant.get("summary"),
                "base_variant_assumptions": variant.get("assumptions", {}),
                "base_conditions": base_conditions, "standard": variant.get("standard"),
                "status": variant.get("status"), "notes": variant.get("notes", ""),
                "default_ignore_provenance": {"problem_ignore_axes": problem.get("ignore_axes", []),
                                               "variant_standard": variant.get("standard"),
                                               "variant_status": variant.get("status")}}
            common = {
                "problem_id": pid, "problem_text": problem.get("statement"),
                "variant_id": vid, "variant_title": variant.get("title"),
                "problem_metadata_ref": problem_ref, "variant_metadata_ref": variant_ref,
                "family_excluded": pid in EXCLUDED,
                "audit_status": "EXCLUDED_FAMILY_UNREVIEWED" if pid in EXCLUDED else "SOURCE_INVENTORIED_UNREVIEWED",
            }
            def add(kind, idx, payload, ptr):
                result = dict(common)
                result.update({"source_kind": kind, "source_index": idx,
                               "source_pointer": ptr, "source_file": path.name, "source_sha256": digest,
                               "raw_content": payload,
                               "measure_text": payload.get("measure") if isinstance(payload, dict) else None,
                               "parameter_text": {k: v for k, v in payload.items() if k in {"parameter", "parameters", "n", "k", "f", "phi"}} if isinstance(payload, dict) else {},
                               "contract_conditions": []})
                if isinstance(payload, dict):
                    result["contract_conditions"].extend(evidence(payload.get("assumes"), ptr+"/assumes", "result_assumption"))
                    result["contract_conditions"].extend(evidence(payload.get("preconditions"), ptr+"/preconditions", "lower_precondition"))
                    for field, role in (("goal", "goal"), ("measure", "measure"), ("time", "measure"), ("bound", "measure"), ("note", "note"), ("notes", "note")):
                        if field in payload:
                            result["contract_conditions"].extend(evidence(payload[field], ptr+"/"+field, role))
                # Evidence receives an explicitly non-semantic candidate label.
                for c in result["contract_conditions"]:
                    c["candidate_enforcement"] = candidate_classification(c["axis_key_path"], c["role"])
                records.append(result)
            for key, kind in (("results", "result"), ("lower_bounds", "lower_bound")):
                for i, item in enumerate(variant.get(key, []) or []):
                    add(kind, i, item, f"{base}/{key}/{i}")
            for i, item in enumerate(variant.get("open", []) or []):
                add("open", i, item, f"{base}/open/{i}")
            opt = variant.get("optimality")
            if isinstance(opt, dict):
                for measure, item in opt.items():
                    add("optimality", measure, item, f"{base}/optimality/{measure}")
    expected = sum(expected_records(json.loads(p.read_text())) for p in sorted(SOURCE.glob("**/*.json"), key=lambda p: p.name))
    return {"schema": "source-contract-inventory-v2", "source_root": str(SOURCE),
            "raw_source_sha256": hashes, "expected_source_record_count": expected,
            "problem_metadata": problems, "variant_metadata": variants_meta, "records": records,
            "certification": "NO AUTOMATIC CERTIFICATION; all classifications are UNREVIEWED candidates."}

def render(data):
    recs = data["records"]
    fam = defaultdict(Counter)
    for r in recs:
        fam[r["problem_id"]][r["source_kind"]] += 1
    lines = ["# Source contract inventory", "", "Generated from the raw problem JSON. This inventory preserves evidence; it does not certify semantic enforcement.", "",
             "**Status:** No automatic certification. Every row is unreviewed, including excluded families. Keyword classifications are candidate evidence only.", "",
             f"Source files: {len(data['raw_source_sha256'])}; extracted records: {len(recs)}; families: {len(fam)}; shared problem metadata: {len(data['problem_metadata'])}; shared variants: {len(data['variant_metadata'])}.", "",
             "Capabilities such as visibility, opacity, multiplicity, lights, frames, scheduler and memory alter the model. They are marked as observation candidates and must not be interpreted as restrictions on admissible worlds.", "",
             "| Family | Results | Lower bounds | Optimality fields | Open records | Audit status |", "|---|---:|---:|---:|---:|---|"]
    for name in sorted(fam):
        c = fam[name]
        status = "EXCLUDED, still inventoried" if name in EXCLUDED else "SOURCE_INVENTORIED_UNREVIEWED"
        lines.append(f"| `{name}` | {c['result']} | {c['lower_bound']} | {c['optimality']} | {c['open']} | {status} |")
    lines += ["", "## Interpretation limits", "", "Each record retains its source file/hash/pointer and exact raw content, record-specific conditions, and references to shared problem and variant metadata. Resolve `problem_metadata_ref` and `variant_metadata_ref` for problem statement/axes/measures/defaults and inherited assumptions, goals, notes, and provenance without duplicating them on each record. `candidate_enforcement` is a routing suggestion only; no condition is marked enforced. Generated statement IDs are intentionally not inferred here.", ""]
    return "\n".join(lines)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="fail if generated files are stale or coverage validation fails")
    args = ap.parse_args()
    data = build()
    errors = []
    source_files = sorted(SOURCE.glob("**/*.json"), key=lambda p: p.name)
    expected_hashes = {p.name for p in source_files}
    if set(data["raw_source_sha256"]) != expected_hashes: errors.append("source file coverage mismatch")
    seen = set()
    source_by_name = {p.name: json.loads(p.read_text()) for p in source_files}
    if len(data["records"]) != data["expected_source_record_count"]: errors.append("expected source record count mismatch")
    if set(data.get("problem_metadata", {})) != expected_hashes: errors.append("shared problem metadata coverage mismatch")
    expected_variant_refs = set()
    for p in source_files:
        src = source_by_name[p.name]
        meta = data.get("problem_metadata", {}).get(p.name)
        if meta is not None:
            for field, value in meta.items():
                if src.get(field) != value: errors.append(f"problem metadata mismatch {p.name}:{field}")
        for vi, v in enumerate(src.get("variants", [])):
            ref = f"{p.name}#/variants/{vi}"
            expected_variant_refs.add(ref)
            vm = data.get("variant_metadata", {}).get(ref)
            if vm is None:
                errors.append(f"missing variant metadata {ref}")
                continue
            checks = {"variant_id": v.get("id", str(vi)), "title": v.get("title"),
                      "statement": v.get("statement"), "summary": v.get("summary"),
                      "base_variant_assumptions": v.get("assumptions", {}),
                      "standard": v.get("standard"), "status": v.get("status"),
                      "notes": v.get("notes", "")}
            if any(vm.get(k) != value for k, value in checks.items()): errors.append(f"variant metadata mismatch {ref}")
            if vm.get("problem_metadata_ref") != p.name: errors.append(f"bad problem metadata reference {ref}")
    if set(data.get("variant_metadata", {})) != expected_variant_refs: errors.append("shared variant metadata coverage mismatch")
    for r in data["records"]:
        key = (r["source_file"], r["source_pointer"])
        if key in seen: errors.append(f"duplicate source record {key}")
        seen.add(key)
        if not r.get("audit_status") or r.get("contract_conditions") is None: errors.append(f"missing audit metadata {key}")
        if r.get("problem_metadata_ref") not in data.get("problem_metadata", {}): errors.append(f"unknown problem metadata reference {key}")
        if r.get("variant_metadata_ref") not in data.get("variant_metadata", {}): errors.append(f"unknown variant metadata reference {key}")
        if any(c.get("classification_status") != "UNREVIEWED" for c in r.get("contract_conditions", [])):
            errors.append(f"condition incorrectly certified {key}")
        try:
            if resolve_pointer(source_by_name[r["source_file"]], r["source_pointer"]) != r["raw_content"]: errors.append(f"raw pointer mismatch {key}")
        except (KeyError, IndexError, TypeError, ValueError): errors.append(f"unresolvable source pointer {key}")
        if r["family_excluded"] != (r["problem_id"] in EXCLUDED): errors.append(f"exclusion mismatch {key}")
    expected_keys = set()
    for p in source_files:
        src = source_by_name[p.name]
        for vi, v in enumerate(src.get("variants", [])):
            b = f"/variants/{vi}"
            for coll in ("results", "lower_bounds", "open"):
                for i, _ in enumerate(v.get(coll, []) or []): expected_keys.add((p.name, f"{b}/{coll}/{i}"))
            opt = v.get("optimality")
            if isinstance(opt, dict):
                for measure in opt: expected_keys.add((p.name, f"{b}/optimality/{measure}"))
    if seen != expected_keys:
        errors.append(f"source coverage mismatch: missing={len(expected_keys-seen)}, extra={len(seen-expected_keys)}")
    if args.check:
        if not DATA.exists() or json.loads(DATA.read_text()) != data: errors.append("contract-inventory.json is stale")
        if not REPORT.exists() or REPORT.read_text() != render(data): errors.append("contract-inventory.md is stale")
    else:
        DATA.parent.mkdir(parents=True, exist_ok=True); REPORT.parent.mkdir(parents=True, exist_ok=True)
        DATA.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        REPORT.write_text(render(data))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"OK: {len(source_files)} source files; {len(data['records'])} records; {len({r['problem_id'] for r in data['records']})} families")

if __name__ == "__main__": main()
