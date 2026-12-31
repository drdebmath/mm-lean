"""Read-only linked-source drift diagnostics, not source or proof certification.

No CLI, registry integration, writes, or semantic/model audit lives here. Inputs
are never modified; all caches are local to one audit invocation.
"""

from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import stat


_NO_CERTIFICATION = "NONE_FROM_DRIFT_AUDIT"
_EXCLUDED = {"exploration-recolourable", "map-construction"}
_COMPARISONS = (
    "family_id_equal", "variant_id_equal", "record_equal",
    "variant_assumptions_equal", "record_assumptions_equal",
)


def _canonical(value):
    # In particular, True and 1 must not compare equal as they do in Python.
    return json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False,
                      separators=(",", ":"))


def _reject_constant(value):
    raise ValueError("nonstandard JSON constant: " + value)


def _pointer_tokens(pointer):
    if not isinstance(pointer, str) or not pointer.startswith("/"):
        raise ValueError("recorded JSON pointer must start with /")
    parts = pointer[1:].split("/")
    if any(re.search(r"~(?![01])", part) for part in parts):
        raise ValueError("invalid JSON pointer escape")
    return [part.replace("~1", "/").replace("~0", "~") for part in parts]


def _at_pointer(document, parts):
    value = document
    for part in parts:
        if isinstance(value, list):
            if re.fullmatch(r"0|[1-9][0-9]*", part) is None:
                raise ValueError("invalid JSON array index: " + part)
            value = value[int(part)]
        elif isinstance(value, dict):
            value = value[part]
        else:
            raise ValueError("JSON pointer crosses a scalar")
    return value


def _read_confined(root, resolved):
    """Open only inside root, refusing symlink races in descendant components.

    Resolution has already allowed in-root symlinks. Opening the resolved path
    component by component prevents a subsequent symlink swap from escaping.
    """
    parts = resolved.relative_to(root).parts
    if not parts:
        raise ValueError("source candidate is the source root")
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for part in parts[:-1]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                            dir_fd=directory)
            os.close(directory)
            directory = child
        fd = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                     dir_fd=directory)
        try:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise ValueError("source candidate is not a regular file")
            with os.fdopen(fd, "rb", closefd=False) as stream:
                return stream.read()
        finally:
            os.close(fd)
    finally:
        os.close(directory)


def audit_linked_source_drift(cat, links):
    """Audit each linked catalogue record once, irrespective of backend count.

    ``links`` is the already ownership-validated list of source_id-bearing rows.
    Unknown/malformed IDs and excluded records still fail closed here. File and
    content problems are diagnostics, never refreshed locators or certificates.
    A byte mismatch blocks the file even when every compared JSON value agrees.
    file_gate MATCH is ONLY a byte/readability diagnostic, never full registry
    acceptance: pointer/context checks can still fail, and nested recorded paths
    accepted here are not the strict resolver's original flat-locator contract.
    """
    known = {}
    for record in cat["records"]:
        sid = record.get("source_id")
        if (not isinstance(sid, str) or not sid.strip()
                or sid != sid.strip() or sid in known):
            raise SystemExit("invalid/duplicate catalogue source_id")
        known[sid] = record
    if not isinstance(links, list):
        raise SystemExit("linked sources must be a list")
    selected = set()
    for link in links:
        sid = link.get("source_id") if isinstance(link, dict) else None
        if not isinstance(sid, str) or sid not in known:
            raise SystemExit("invalid linked source_id: " + repr(sid))
        record = known[sid]
        if record.get("excluded_family") or record.get("family") in _EXCLUDED:
            raise SystemExit("excluded linked source_id: " + sid)
        selected.add(sid)

    root = None
    root_error = ""
    try:
        root_text = cat.get("source_root")
        if not isinstance(root_text, str) or "\x00" in root_text:
            raise ValueError("source_root must be an absolute path")
        lexical_root = Path(root_text)
        if not lexical_root.is_absolute() or ".." in lexical_root.parts:
            raise ValueError("source_root must be absolute without traversal")
        root = lexical_root.resolve()
    except (OSError, RuntimeError, ValueError) as error:
        root_error = str(error)

    # File rows are keyed by the *recorded* path and expected hash. Actual reads
    # and JSON parses are separately cached by resolved path, even if two stored
    # snapshots reference that path with different expected hashes.
    file_cache = {}
    read_cache = {}
    discoveries = {}
    no_document = object()  # JSON null is a parsed value, not a read failure.

    def inspect_file(locator):
        recorded = locator.get("file") if isinstance(locator, dict) else None
        expected = locator.get("sha256") if isinstance(locator, dict) else None
        # Malformed snapshots (including non-finite values supplied in memory)
        # must produce diagnostics rather than aborting cache-key construction.
        def snapshot_key(value):
            try:
                return _canonical(value)
            except (ValueError, TypeError, RecursionError):
                return repr(value)
        key = (snapshot_key(recorded), snapshot_key(expected))
        if key in file_cache:
            return file_cache[key]
        row = {"recorded_path": deepcopy(recorded),
               "snapshot_sha256": deepcopy(expected), "candidate": None,
               "current_sha256": None, "status": "INVALID_PATH",
               "file_gate": "BLOCKED", "diagnostic": ""}
        document = no_document
        try:
            if root_error:
                raise ValueError(root_error)
            if not isinstance(recorded, str) or "\x00" in recorded:
                raise ValueError("recorded file must be an absolute path")
            path = Path(recorded)
            if not path.is_absolute() or ".." in path.parts:
                raise ValueError("recorded file must be absolute without traversal")
            if not path.is_relative_to(lexical_root):
                raise ValueError("recorded path is outside source_root")
            resolved = path.resolve()
            if not resolved.is_relative_to(root):
                raise ValueError("recorded path escapes source_root through a symlink")
            if not isinstance(expected, str) or re.fullmatch(r"[0-9a-f]{64}", expected) is None:
                row["status"] = "INVALID_SNAPSHOT"
                row["diagnostic"] = "snapshot sha256 must contain 64 lowercase hexadecimal digits"
            else:
                # A present original is authoritative, including broken symlinks
                # and non-regular files: do not search for a nicer replacement.
                original = path.exists() or path.is_symlink()
                if original:
                    candidates = [path]
                else:
                    if path.name not in discoveries:
                        discoveries[path.name] = sorted(
                            (p for p in root.rglob("*") if p.name == path.name),
                            key=str)
                    candidates = discoveries[path.name]
                if not candidates:
                    row["status"] = "MISSING"
                    row["diagnostic"] = "recorded file missing; no basename candidate"
                elif len(candidates) != 1:
                    row["status"] = "AMBIGUOUS"
                    row["diagnostic"] = "multiple basename candidates; hashes are not a tie-breaker"
                    row["candidates"] = [str(p) for p in candidates]
                else:
                    candidate = candidates[0]
                    row["candidate"] = str(candidate)
                    resolved = candidate.resolve()
                    if not resolved.is_relative_to(root):
                        raise ValueError("candidate escapes source_root through a symlink")
                    if not candidate.is_file():
                        raise ValueError("candidate is not a regular file")
                    cache_key = str(resolved)
                    if cache_key not in read_cache:
                        digest, parsed, error = None, None, None
                        try:
                            raw = _read_confined(root, resolved)
                            digest = hashlib.sha256(raw).hexdigest()
                            try:
                                parsed = json.loads(raw, parse_constant=_reject_constant)
                                # Reject overflow to infinity (e.g. 1e999), too.
                                _canonical(parsed)
                            except (ValueError, TypeError, UnicodeError, RecursionError) as exc:
                                error = ("INVALID_JSON", "invalid current JSON: " + str(exc))
                        except (OSError, ValueError) as exc:
                            error = ("INVALID_PATH", "cannot read confined source: " + str(exc))
                        read_cache[cache_key] = digest, parsed, error
                    digest, document, error = read_cache[cache_key]
                    row["current_sha256"] = digest
                    if error:
                        row["status"], row["diagnostic"] = error
                        document = no_document
                    elif digest != expected:
                        row["status"] = "FILE_DRIFT"
                        row["diagnostic"] = "current bytes differ from snapshot; file gate remains blocked"
                    else:
                        row["status"] = "BYTE_MATCH" if original else "RELOCATED_BYTE_MATCH"
                        row["file_gate"] = "MATCH"
                        row["diagnostic"] = "snapshot bytes match; no semantic certification"
        except (OSError, RuntimeError, ValueError) as error:
            row["status"] = "INVALID_PATH"
            row["diagnostic"] = str(error)
        file_cache[key] = row, document
        return row, document

    rows = []
    for sid in sorted(selected):
        snapshot = known[sid]
        locator = snapshot.get("source_locator")
        file_row, document = inspect_file(locator)
        row = {"source_id": sid, "source_locator": deepcopy(locator),
               "candidate": file_row["candidate"],
               "file_status": file_row["status"],
               "file_gate": file_row["file_gate"],
               **dict.fromkeys(_COMPARISONS), "context_equal": False}
        diagnostics = [file_row["diagnostic"]]

        def compare(field, current, expected):
            try:
                row[field] = _canonical(current) == _canonical(expected)
            except (ValueError, TypeError, RecursionError) as error:
                diagnostics.append("INVALID_SNAPSHOT/comparison: " + str(error))

        if document is not no_document:
            if isinstance(document, dict) and "id" in document:
                if "family" in snapshot:
                    compare("family_id_equal", document["id"], snapshot["family"])
            else:
                diagnostics.append("current JSON has no family id")
            try:
                parts = _pointer_tokens(locator.get("json_pointer"))
                if (len(parts) < 3 or parts[0] != "variants"
                        or re.fullmatch(r"0|[1-9][0-9]*", parts[1]) is None):
                    raise ValueError("record pointer must descend from /variants/<index>/")
                # Never search by variant ID: a reordered variant must be visible.
                variant = _at_pointer(document, parts[:2])
                if not isinstance(variant, dict):
                    raise ValueError("recorded variant ancestor is not an object")
                if "id" in variant and "variant" in snapshot:
                    compare("variant_id_equal", variant["id"], snapshot["variant"])
                else:
                    diagnostics.append("missing current or snapshot variant id")
                preserved = snapshot.get("preserved_assumptions")
                if isinstance(preserved, dict) and "variant" in preserved:
                    compare("variant_assumptions_equal", variant.get("assumptions", {}),
                            preserved["variant"])
                else:
                    diagnostics.append("INVALID_SNAPSHOT: missing preserved variant assumptions")
                current = _at_pointer(document, parts)
                if "raw_record" in snapshot:
                    compare("record_equal", current, snapshot["raw_record"])
                else:
                    diagnostics.append("INVALID_SNAPSHOT: missing raw_record")
                if isinstance(preserved, dict) and "record" in preserved:
                    assumes = (current.get("assumes", current.get("assumptions", {}))
                               if isinstance(current, dict) else {})
                    compare("record_assumptions_equal", assumes, preserved["record"])
                else:
                    diagnostics.append("INVALID_SNAPSHOT: missing preserved record assumptions")
            except (KeyError, IndexError, TypeError, ValueError, OverflowError) as error:
                diagnostics.append("recorded JSON pointer error (no reattachment): " + str(error))
            unequal = [field for field in _COMPARISONS if row[field] is False]
            if unequal:
                diagnostics.append("different: " + ", ".join(unequal))
        row["context_equal"] = all(row[field] is True for field in _COMPARISONS)
        row["diagnostic"] = "; ".join(diagnostics)
        rows.append(row)

    files = [value[0] for _, value in sorted(file_cache.items())]
    return {
        "scope": "OWNERSHIP_LINKED_SOURCE_RECORDS_ONLY",
        "file_gate_scope": "BYTES_AND_READABILITY_ONLY_NOT_FULL_REGISTRY_ACCEPTANCE",
        "records": rows,
        "files": files,
        "counts": {
            "records": len(rows), "files": len(files),
            "file_gate_blocked_records": sum(row["file_gate"] == "BLOCKED" for row in rows),
            "raw_record_equal": sum(row["record_equal"] is True for row in rows),
            "variant_assumptions_equal": sum(row["variant_assumptions_equal"] is True for row in rows),
            "context_equal": sum(row["context_equal"] is True for row in rows),
        },
        "source_certification": _NO_CERTIFICATION,
        "proof_certification": _NO_CERTIFICATION,
        "writes_performed": False,
        "family_defaults_audited": False,
        "models_audited": False,
        "theorem_semantics_audited": False,
    }
