"""The text of the generated claims (12 Nov 2026).

Since the split, the claims are one file per family, `MobilityMatters/Formalization/Claims/
<Family>.lean`, and `Formalization/Claims.lean` only imports them.  Scripts that parse the claims
read them through `claims_text()`: the family files concatenated in name order, each with its own
`namespace Claims` … `end Claims` around `namespace <family>` … `end <family>`, so a regex over
`namespace <family>` blocks or `def` lines works as it did on the single file.
"""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLAIMS_DIR = os.path.join(ROOT, "MobilityMatters", "Formalization", "Claims")


def claims_files(root=ROOT):
    """Every claims file, the per-variant ones included (`Claims/<Family>/<Variant>.lean`, since
    12 Nov 2026), in path order."""
    d = os.path.join(root, "MobilityMatters", "Formalization", "Claims")
    out = []
    for r, _dirs, files in os.walk(d):
        out += [os.path.join(r, f) for f in files if f.endswith(".lean")]
    return sorted(out)


def claims_text(root=ROOT, read=None):
    """The concatenated family claims files; `read(path)` may be given to read a file."""
    parts = []
    for p in claims_files(root):
        if read is not None:
            parts.append(read(p))
        else:
            with open(p, encoding="utf-8") as fh:
                parts.append(fh.read())
    return "\n".join(parts)
