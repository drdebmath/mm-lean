"""The header of the library's Lean files: every file is a module with public imports and public, exposed definitions."""
import re

HEADER = "@[expose] public section"
# reads an import line of a module or of a plain file
IMPORT_LINE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")


def as_module(text):
    """Generators build a plain file (`import ...` lines first) and pass it through here when they write it."""
    lines = text.split("\n")
    if "module" in lines[:1]:
        return text
    imps = [i for i, l in enumerate(lines) if l.startswith("import ")]
    if not imps:
        return "module\n\n" + HEADER + "\n\n" + text
    for i in imps:
        lines[i] = "public " + lines[i]
    lines.insert(imps[-1] + 1, "\n" + HEADER)
    lines.insert(imps[0], "module\n")
    return "\n".join(lines)
