"""Page-level caching for the builders that write many pages (24 Nov 2026).

A page is rendered again only when one of its inputs changed since it was last written; an accepted
result's page, a report or an assumption page is built once and then kept, with a record of what it
was built from.  The record of each builder is `site/.page-stamps/<builder>.json`:

    {page: {"key": ..., "out": sha1 of the page written, "deps": [[kind, path, value], ...]}}

A page is kept when all of these hold:

* its **key** is unchanged: a hash of the code (every module of `site/` and `scripts/` loaded by the
  builder), of the builder's *shared* inputs (the data it loaded before rendering, which every page
  may read, e.g. the survey's atlas), and of the page's own *key* (the item it shows: the card, the
  report's arguments, the Lean file's text);
* every file the page's rendering **read** is unchanged: while a page renders, the files it opens,
  the existence tests it makes and the directories it lists are recorded (`trace`), and compared
  with the disk the next time (an HTML page that is read is compared without its "Built" date);
* the page on disk is still the one written (its sha1).

Otherwise the page is rendered and written as before.  `SITE_FULL=1` (or `build_all.py --full`)
ignores the records: every page is rendered, and the records are written afresh.  An index page that
summarises many items is not cached: the builders write it every time.

Data a builder reads before the first page and keeps in memory is not seen by the trace: it must go
into `shared` (or into the page's key).  `progressdata.read` reports its memoised reads to the trace.
"""
from __future__ import annotations

import builtins
import hashlib
import io
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
BASE = os.path.dirname(LEAN)              # paths of the records are relative to this
STAMPS = os.path.join(HERE, ".page-stamps")
FULL = os.environ.get("SITE_FULL") == "1" or "--full" in sys.argv

_BUILT = re.compile(rb"Built (?:on )?[^<\n]*")

# ---------------------------------------------------------------- digests


def sha(data):
    if isinstance(data, str):
        data = data.encode("utf-8")
    return hashlib.sha1(data).hexdigest()


def canonical(value):
    """A stable text for a key: JSON with sorted keys; sets sorted; other objects by repr."""
    def default(o):
        if isinstance(o, (set, frozenset)):
            return sorted(o, key=repr)
        if hasattr(o, "__dict__"):
            return {"__class__": type(o).__name__, **{k: v for k, v in vars(o).items()}}
        return repr(o)
    return json.dumps(value, sort_keys=True, default=default, ensure_ascii=False)


_FILE_DIGESTS = {}


def file_digest(path):
    """sha1 of a file (None when it is missing); an HTML page without its "Built" date."""
    try:
        st = os.stat(path)
    except OSError:
        return None
    if not _ORIG_ISFILE(path):
        return "dir"
    key = (path, st.st_mtime_ns, st.st_size)
    if key not in _FILE_DIGESTS:
        with _ORIG_OPEN(path, "rb") as f:
            data = f.read()
        if path.endswith(".html"):
            data = _BUILT.sub(b"Built", data)
        _FILE_DIGESTS[key] = sha(data)
    return _FILE_DIGESTS[key]


def dir_digest(path):
    try:
        return sha("\n".join(sorted(_ORIG_LISTDIR(path))))
    except OSError:
        return None


def files_digest(paths):
    """One digest for many files (their paths and contents)."""
    h = hashlib.sha1()
    for p in sorted(paths):
        h.update(p.encode("utf-8") + b"\0" + str(file_digest(p)).encode() + b"\0")
    return h.hexdigest()


_CODE = None


def code_digest():
    """The code of the builder: every loaded module of site/ and scripts/ (and the builder itself)."""
    global _CODE
    if _CODE is None:
        roots = (HERE + os.sep, os.path.join(LEAN, "scripts") + os.sep)
        files = {os.path.abspath(sys.argv[0])} if sys.argv and sys.argv[0].endswith(".py") else set()
        for m in list(sys.modules.values()):
            f = getattr(m, "__file__", None)
            if f and os.path.abspath(f).startswith(roots) and f.endswith(".py"):
                files.add(os.path.abspath(f))
        _CODE = files_digest(files)
    return _CODE


# ---------------------------------------------------------------- the trace of a rendering

_ORIG_OPEN = io.open
_ORIG_LISTDIR = os.listdir
_ORIG_SCANDIR = os.scandir
_ORIG_EXISTS, _ORIG_ISFILE, _ORIG_ISDIR = os.path.exists, os.path.isfile, os.path.isdir
_TRACES = []          # the dependency dicts of the renderings in progress


def _rel(path):
    return os.path.relpath(os.path.abspath(os.fspath(path)), BASE)


def note_file(path):
    if _TRACES:
        _TRACES[-1][("f", _rel(path))] = None


def _open(file, mode="r", *args, **kwargs):
    if _TRACES and isinstance(file, (str, bytes, os.PathLike)) and not any(c in mode for c in "wax+"):
        note_file(os.fsdecode(file) if isinstance(file, bytes) else file)
    return _ORIG_OPEN(file, mode, *args, **kwargs)


def _tester(kind, fn):
    def test(path):
        result = fn(path)
        if _TRACES:
            try:
                _TRACES[-1][(kind, _rel(path))] = result
            except TypeError:
                pass
        return result
    return test


def _listdir(path="."):
    if _TRACES:
        _TRACES[-1][("d", _rel(path))] = None
    return _ORIG_LISTDIR(path)


def _scandir(path="."):
    if _TRACES and not isinstance(path, int):
        _TRACES[-1][("d", _rel(path))] = None
    return _ORIG_SCANDIR(path)


builtins.open = io.open = _open
os.listdir, os.scandir = _listdir, _scandir
os.path.exists = _tester("exists", _ORIG_EXISTS)
os.path.isfile = _tester("isfile", _ORIG_ISFILE)
os.path.isdir = _tester("isdir", _ORIG_ISDIR)

_TESTS = {"exists": _ORIG_EXISTS, "isfile": _ORIG_ISFILE, "isdir": _ORIG_ISDIR}


def _value(kind, rel):
    path = os.path.join(BASE, rel)
    if kind == "f":
        return file_digest(path)
    if kind == "d":
        return dir_digest(path)
    return _TESTS[kind](path)


# ---------------------------------------------------------------- the cache of one builder

class PageCache:
    """The pages of one builder: `page(path, key, render)` writes a page unless it is up to date."""

    def __init__(self, builder, shared=None):
        self.builder = builder
        self.file = os.path.join(STAMPS, builder + ".json")
        self.old = {}
        if not FULL:
            try:
                with _ORIG_OPEN(self.file, encoding="utf-8") as f:
                    self.old = json.load(f)
            except (OSError, ValueError):
                self.old = {}
        self.new = {}
        self.base = sha(code_digest() + "\0" + canonical(shared))
        self.kept = self.rendered = 0

    def fresh(self, rel, key):
        rec = self.old.get(rel)
        if not rec or rec.get("key") != key:
            return False
        if file_digest(os.path.join(HERE, rel)) != rec.get("out"):
            return False
        return all(_value(kind, path) == value for kind, path, value in rec.get("deps", []))

    def page(self, path, key, render):
        """Write `render()` to `path` unless the page is up to date; True when it was written."""
        rel = os.path.relpath(path, HERE)
        k = sha(self.base + "\0" + canonical(key))
        if self.fresh(rel, k):
            self.new[rel] = self.old[rel]
            self.kept += 1
            return False
        deps = {}
        _TRACES.append(deps)
        try:
            text = render()
        finally:
            _TRACES.pop()
            if _TRACES:                                  # a nested rendering: the outer one read it too
                _TRACES[-1].update(deps)
        with _ORIG_OPEN(path, "w", encoding="utf-8") as f:
            f.write(text)
        out = file_digest(path)
        self.new[rel] = {"key": k, "out": out,
                         "deps": sorted([kind, p, _value(kind, p)] for kind, p in deps)}
        self.rendered += 1
        return True

    def save(self):
        """Write the record (only the pages of this run: a page no longer built is forgotten)."""
        os.makedirs(STAMPS, exist_ok=True)
        tmp = self.file + ".tmp"
        with _ORIG_OPEN(tmp, "w", encoding="utf-8") as f:
            json.dump(self.new, f, sort_keys=True, indent=0)
        os.replace(tmp, self.file)
        print(f"{self.builder}: {self.rendered} pages rendered, {self.kept} kept (unchanged inputs)"
              + (" [SITE_FULL]" if FULL else ""))
