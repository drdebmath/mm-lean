#!/bin/zsh
# Rebuild the Mobility Matters in Lean website (served from site/ on port 8770) without Lean.
# Run by the launch agent com.lean-hub.site-autobuild: on changes to the survey trackers,
# the generated claims or the hub database, and every 15 minutes. One build at a time;
# skips when nothing it reads has changed since the last successful build.
set -u
ROOT=../Lean
LOCK=/tmp/lean-site-autobuild.lock
STAMP=$ROOT/site/.autobuild-stamp
if ! mkdir "$LOCK" 2>/dev/null; then
  # stale lock (older than 20 min) is cleared, otherwise another build is running
  if [[ -n $(find "$LOCK" -maxdepth 0 -mmin +20 2>/dev/null) ]]; then rm -rf "$LOCK"; mkdir "$LOCK" || exit 0; else exit 0; fi
fi
trap 'rm -rf "$LOCK"' EXIT
if [[ -f $STAMP ]]; then
  changed=$(find $ROOT/site/*.py $ROOT/verify/survey $ROOT/MobilityMatters/Formalization $ROOT/MobilityMatters/Survey \
    ../MobilityMatters/data/problems ../lean-hub/hub.db \
    ../lean-hub/hub.db-wal $ROOT/site/results_src \
    -newer $STAMP -type f \( -name '*.py' -o -name '*.md' -o -name '*.lean' -o -name '*.json' -o -name 'hub.db*' \) -print -quit 2>/dev/null)
  [[ -z $changed ]] && exit 0
fi
touch $STAMP.new
echo "== $(date '+%F %T') rebuild (trigger: ${changed:-first run})"
OUT=$(mktemp -t lean-site-build)
# the coverage report is a reproducible output of the generators; a stale one stopped most site
# builds on 16-18 Nov 2026 ("Coverage report is stale"), so it is regenerated before every build
cd $ROOT && nice -n 10 /opt/homebrew/bin/python3 scripts/coverage_report.py > $OUT 2>&1
rc=$?
if [[ $rc -eq 0 ]]; then
  SITE_SKIP=build_examples.py SITE_JOBS=${SITE_JOBS:-6} nice -n 10 /opt/homebrew/bin/python3 site/build_all.py >> $OUT 2>&1
  rc=$?
fi
if [[ $rc -eq 0 ]]; then tail -4 $OUT; mv $STAMP.new $STAMP
else  # keep the failing builder's messages in the log, not only the last lines
  # coverage_report.py's own refusals ("stale", "Unmatched definitions") match none of these words,
  # so print the tail when the grep finds nothing (23 Nov 2026: 15 failures logged with no reason)
  msg=$(grep -nE -B2 -A12 "FAIL|Traceback|Error|error:" $OUT | tail -80)
  if [[ -n $msg ]]; then echo "$msg"; else tail -20 $OUT; fi
  rm -f $STAMP.new; echo "build failed (exit $rc)"; fi
rm -f $OUT
