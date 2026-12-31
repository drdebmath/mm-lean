#!/usr/bin/env python3
"""Build every page of the site, in order.

Each builder is a separate script in `site/`; this one runs them all with the same interpreter
(this one) and the same working directory (`site/`), so that `import md` and friends work.
A builder that is not present is skipped; a builder that fails or takes more than ten minutes
is reported, and the rest are still run.  No builder imports another one: what they share lives
in library modules (`sitelib`, `atlas`, `progressdata`, `leanindex`, `reportsdata`, `proofrender`,
`ringhand`, `crashfig`, `pagecache`, `layout`, `md`, ...).

    python3 Lean/site/build_all.py              # every builder (the default)
    python3 Lean/site/build_all.py --changed    # only the builders whose inputs changed
    python3 Lean/site/build_all.py --full       # every builder, and every page (no page cache)

`build_examples.py` runs Lean (`lake build`, and `lake env lean` on the examples whose text
changed).  When the build directory is in use by other work, leave it out:

    SITE_SKIP=build_examples.py python3 Lean/site/build_all.py

(`SITE_SKIP` is a comma-separated list of builders; their pages are left as they are.)

**Inputs and incremental builds** (user instruction, 24 Nov 2026: "compartmentalize the site build;
dependencies should be less").  `INPUTS` below names, for every builder, the files it reads:
its own code and the library modules it imports (found by reading the `import` statements, in
`site/` and `scripts/`), and the data it reads (globs relative to `Lean/`).  After a successful run
the digest of a builder's inputs is recorded in `site/.build-stamps.json` (with a cache of file
hashes keyed by size and modification time, so unchanged files are not read again).  With
`--changed` (or `SITE_INCREMENTAL=1`) a builder runs only when the digest differs from its last
successful run, or when it has no record; the builders of the last stage (`LATE`, which summarise
the others) also run whenever a builder of the first stage ran.  A builder in `ALWAYS` (inputs that
cannot be pinned to files) runs every time.  A full build (the default) runs everything and
refreshes the records.

**Pages** (`pagecache.py`): the builders of many pages (assumptions, reports, Lean files, results)
keep a record per page and render only the pages whose own inputs changed.  `--full` (or
`SITE_FULL=1`) ignores those records too.
"""
import ast
import glob
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
SCRIPTS_DIR = os.path.join(LEAN, "scripts")
STAMPS = os.path.join(HERE, ".build-stamps.json")

SCRIPTS = [
    "build.py",
    "build_contributing.py",
    "build_explainers.py",
    "build_reports.py",
    "build_assumptions.py",
    "build_examples.py",
    "build_human_proof.py",
    "build_hand_lean.py",
    "build_new_result.py",
    "build_crash.py",
    "build_crash_lean.py",
    "build_crash_terminating_lean.py",
    "build_lean.py",
    "build_verification.py",
    "build_progress.py",
    "build_open_problems.py",
    "build_parallels.py",
    "build_false_results.py",
    "build_results.py",
    "build_library.py",
    "build_about.py",
    "build_graph.py",
    "build_changes.py",
    "build_search.py",
]

TIMEOUT = 600          # seconds per builder (23 Nov 2026: build_assumptions.py took ~95 s alone before the
#                        ledger's data was memoised, 24 Nov 2026; it now takes about 10 s)


# Builders that read other builders' pages (build_false_results links to report-*/lean-* pages only
# when they exist; the last five pages summarise the others): they run after the first stage.
LATE = {"build_false_results.py", "build_results.py", "build_library.py", "build_about.py", "build_graph.py",
        "build_changes.py", "build_search.py"}
# Builders whose pages others of the first stage read (the report pages: their titles on the Lean
# pages, their existence on the home page and the explainers): with SITE_JOBS > 1 they run first.
EARLY = {"build_reports.py"}

# ---------------------------------------------------------------- the inputs of each builder
#
# Globs relative to Lean/ (`../` reaches the sibling folders), `**` recursive.  The code of a
# builder (itself and the modules it imports from site/ and scripts/) is added automatically.
# Pages of the site that a builder reads are inputs too (with their "Built" date ignored).

HUB_DB = os.environ.get("LEAN_HUB_DB", os.path.join(os.path.dirname(LEAN), "lean-hub", "hub.db"))
HUB = [HUB_DB, HUB_DB + "-wal"]
LEANSRC = ["MobilityMatters.lean", "MobilityMatters/**/*.lean"]
ATLAS = ["../MobilityMatters/data/**/*.json"]
#: Everything `progressdata` (the ledger) reads: the trackers and the other verify/ notes, the
#: generated claims and the library, the survey data, the library's data files and plans.
LEDGER = LEANSRC + ATLAS + ["verify/**/*.md", "data/*.json", "docs/*.md", "scripts/*.json"]
REPORT_PAGES = ["site/report-*.html"]

INPUTS = {
    "build.py": ["MobilityMatters/Theorems/RendezvousSSync.lean", "MobilityMatters/Common/Schedule.lean",
                 "site/template.html"],
    "build_contributing.py": LEANSRC + HUB,
    "build_explainers.py": LEANSRC + ["site/explainers_src/*", "site/explainers_src/anim/*", "site/refanim.js", "site/explainers_published.json",
                                      "site/false_results.json", "site/deps_src/decls.tsv"]
                           + REPORT_PAGES + ["site/lean-*.html", "site/results/*.html"],
    "build_reports.py": ["proof/*.md", "verify/survey/NEW-RESULTS.md"] + ATLAS,
    # the assumption pages (atlas, Lean sources, index) and the home and status pages (the ledger,
    # the audit from the hub, the reports, the results, the refutations)
    "build_assumptions.py": LEDGER + HUB + ["data/representatives.json", "data/assumption-index.json",
                                            "proof/*.md", "site/results_src/*.md", "site/explainers_src/*",
                                            "site/explainers_published.json", "site/deps_src/decls.tsv"]
                            + REPORT_PAGES,
    "build_examples.py": LEANSRC + ATLAS + ["Examples/**/*.lean", "data/representatives.json",
                                            "data/assumption-index.json", "scripts/*_assumption_files.json"],
    "build_human_proof.py": ["proof/human-proof.md"],
    "build_hand_lean.py": ["MobilityMatters/Theorems/RingObliviousHand.lean",
                           "MobilityMatters/Theorems/RingOblivious.lean",
                           "MobilityMatters/Theorems/RingOblivious/Core.lean"],
    "build_new_result.py": ["MobilityMatters/Theorems/RingOblivious.lean",
                            "MobilityMatters/Theorems/RingOblivious/Core.lean"],
    "build_crash.py": ["proof/crash-colours.md"],
    "build_crash_lean.py": ["MobilityMatters/Theorems/RingCrash.lean", "MobilityMatters/Theorems/RingOblivious.lean",
                            "MobilityMatters/Theorems/RingOblivious/Core.lean",
                            "MobilityMatters/Theorems/RingObliviousHand.lean"],
    "build_crash_terminating_lean.py": ["MobilityMatters/Theorems/RingCrashTerminating*.lean",
                                        "MobilityMatters/Theorems/RingCrashTerminating/**/*.lean"],
    "build_lean.py": LEANSRC + ["data/ring-formalization-progress-2026-10-26.json", "site/deps_src/decls.tsv"]
                     + REPORT_PAGES,
    "build_verification.py": ["verify/*.md"],
    "build_progress.py": LEDGER,
    "build_open_problems.py": LEDGER + REPORT_PAGES,
    "build_parallels.py": LEDGER + ["site/deps_src/decls.tsv"],
    "build_false_results.py": LEDGER + ["site/false_results.json", "site/explainers_src/*",
                                        "site/explainers_published.json"] + REPORT_PAGES + ["site/lean-*.html"],
    "build_results.py": LEDGER + HUB + ["site/results_src/*", "ownscratch/pinned/data/**/*.json",
                                        "site/statements/*.html"],
    "build_library.py": ["docs/library-redesign.md", "scratch/compaction-queue.md", "OPENCODE.md",
                         "docs/proposal-*.md"],
    "build_about.py": ["CITATION.cff", "site/results_src/accepted.json"],
    "build_changes.py": ["site/results_src/accepted.json"],
    "build_search.py": ["site/*.html", "site/*/*.html", "site/statements/**/*.html"],
    "build_graph.py": ["site/deps_src/decls.tsv", "site/build_reuse.py", "site/graph/viewer.js", "site/graph/viewer_bg.wasm", "site/graph/results/index.bin",
                       "site/graph/files/index.bin"],
}

#: Builders whose output depends on more than files: build_examples.py runs Lean (its messages depend
#: on the state of the build directory), so it runs every time it is not skipped.
ALWAYS = {"build_examples.py"}


def code_closure(script):
    """The builder and every module of site/ and scripts/ it imports, directly or not."""
    seen, todo = set(), [os.path.join(HERE, script)]
    while todo:
        path = todo.pop()
        if path in seen or not os.path.isfile(path):
            continue
        seen.add(path)
        try:
            with open(path, encoding="utf-8") as f:
                tree = ast.parse(f.read())
        except (OSError, SyntaxError):
            continue
        for node in ast.walk(tree):
            names = []
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module and not node.level:
                names = [node.module]
            for n in names:
                top = n.split(".")[0]
                for d in (HERE, SCRIPTS_DIR):
                    cand = os.path.join(d, top + ".py")
                    if os.path.isfile(cand):
                        todo.append(cand)
                        break
    return sorted(seen)


_GLOBS = {}


def input_files(name):
    """The files a builder reads: its code, and the files its globs match now."""
    files = set(code_closure(name))
    for pat in INPUTS.get(name, []):
        full = pat if os.path.isabs(pat) else os.path.normpath(os.path.join(LEAN, pat))
        if full not in _GLOBS or "site" + os.sep in full:  # the site's pages change during the build
            _GLOBS[full] = [p for p in glob.glob(full, recursive=True) if os.path.isfile(p)]
        files.update(_GLOBS[full])
    return sorted(files)


class Hasher:
    """sha1 of files, with a cache keyed by (size, mtime) kept in the stamps file."""

    def __init__(self, cache):
        self.cache = cache
        self.used = {}

    def file(self, path):
        try:
            st = os.stat(path)
        except OSError:
            return "missing"
        key = [st.st_size, st.st_mtime_ns]
        hit = self.used.get(path) or self.cache.get(path)
        if hit and hit[:2] == key:
            self.used[path] = hit
            return hit[2]
        with open(path, "rb") as f:
            data = f.read()
        if path.endswith(".html"):                       # a page of the site: its date does not count
            import re
            data = re.sub(rb"Built (?:on )?[^<\n]*", b"Built", data)
        h = hashlib.sha1(data).hexdigest()
        self.used[path] = key + [h]
        return h

    def digest(self, name):
        h = hashlib.sha1()
        for p in input_files(name):
            h.update(os.path.relpath(p, LEAN).encode() + b"\0" + self.file(p).encode() + b"\0")
        # a pattern that matches nothing is part of the inputs too (a file may appear there)
        h.update(json.dumps(INPUTS.get(name, [])).encode())
        return h.hexdigest()


def load_stamps():
    try:
        with open(STAMPS, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def save_stamps(stamps, hasher):
    stamps["_files"] = hasher.used                       # only the files still read by some builder
    tmp = STAMPS + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(stamps, f, indent=0, sort_keys=True)
    os.replace(tmp, STAMPS)


# ---------------------------------------------------------------- running

def run_one(name, skip):
    """(name, line, ok, seconds) for one builder."""
    path = os.path.join(HERE, name)
    if name in skip:
        return name, f"{name:32s} skipped  (SITE_SKIP; its pages are not rebuilt)", True, 0.0
    if not os.path.isfile(path):
        return name, f"{name:32s} skipped  (not present)", True, 0.0
    t = time.monotonic()
    try:
        proc = subprocess.run([sys.executable, name], cwd=HERE, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return name, f"{name:32s} FAILED   (timeout after {TIMEOUT}s)", False, time.monotonic() - t
    except OSError as exc:
        return name, f"{name:32s} FAILED   ({exc})", False, time.monotonic() - t
    dt = time.monotonic() - t
    if proc.returncode == 0:
        return name, f"{name:32s} ok       ({dt:.0f} s)", True, dt
    return name, f"{name:32s} FAILED   (exit status {proc.returncode})", False, dt


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    incremental = "--changed" in argv or os.environ.get("SITE_INCREMENTAL") == "1"
    if "--full" in argv:
        os.environ["SITE_FULL"] = "1"                    # the builders' page caches render every page
        incremental = False
    failures = []
    skip = {s.strip() for s in os.environ.get("SITE_SKIP", "").split(",") if s.strip()}
    # SITE_JOBS (user instruction, 24 Nov 2026: the review and accept process must be faster):
    # builders with disjoint outputs run at once; 1 keeps the old one-at-a-time order
    jobs = max(1, int(os.environ.get("SITE_JOBS", "1")))
    if jobs == 1 and not incremental:
        stages = [SCRIPTS]
    elif jobs == 1:                                      # incremental: LATE after the others
        stages = [[n for n in SCRIPTS if n not in LATE], [n for n in SCRIPTS if n in LATE]]
    else:
        stages = [[n for n in SCRIPTS if n in EARLY],
                  [n for n in SCRIPTS if n not in LATE | EARLY and n != "build_examples.py"],
                  [n for n in SCRIPTS if n == "build_examples.py"],   # runs Lean: alone
                  [n for n in SCRIPTS if n in LATE and n != "build_search.py"],
                  [n for n in SCRIPTS if n == "build_search.py"]]   # reads every page: after all
    stamps = load_stamps()
    hasher = Hasher(stamps.get("_files", {}))
    first_ran = False                                    # a builder outside LATE (and examples) ran
    t0 = time.monotonic()
    from concurrent.futures import ThreadPoolExecutor
    for stage in stages:
        todo, digests = [], {}
        for n in stage:
            if n in skip or not os.path.isfile(os.path.join(HERE, n)):
                todo.append(n)                           # reported as skipped by run_one
                continue
            # the digest is taken before the run: the inputs as this run saw them
            digests[n] = hasher.digest(n)
            if incremental and n not in ALWAYS and stamps.get(n) == digests[n] \
                    and not (n in LATE and first_ran):
                print(f"{n:32s} unchanged (inputs as at its last successful run)", flush=True)
                continue
            todo.append(n)
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(lambda n: run_one(n, skip), todo))
        for name, line, ok, _ in results:
            print(line, flush=True)
            if name in skip or name not in digests:
                continue
            if ok:
                stamps[name] = digests[name]
                if name not in LATE and name != "build_examples.py":
                    first_ran = True
            else:
                failures.append(name)
                stamps.pop(name, None)                   # run it again next time
    save_stamps(stamps, hasher)
    took = f" in {time.monotonic() - t0:.0f} s"
    if failures:
        print(f"\n{len(failures)} builder(s) failed{took}: " + ", ".join(failures))
        return 1
    print("\nall builders succeeded" + (f" ({len(skip)} skipped)" if skip else "") + took
          + (" (incremental)" if incremental else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
