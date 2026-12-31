#!/bin/sh
# cmp_indep.sh INDEPLOG TSEARCHLOG: compare per-initial-configuration verdicts (solution / none)
grep ' : ' "$1" | sed 's/ : \([A-Za-z]*\).*/|\1/' | sort > ${TMPDIR:-/tmp}/cmp_a.$$
grep '^INIT' "$2" | sed 's/^INIT //; s/ *| nodes [0-9]* sols \([0-9]*\).*/|\1/' | sed 's/|0$/|none/; s/|[1-9][0-9]*$/|SOL/' | sort > ${TMPDIR:-/tmp}/cmp_b.$$
echo "indep lines: $(wc -l < ${TMPDIR:-/tmp}/cmp_a.$$)  agree: $(join -t'|' ${TMPDIR:-/tmp}/cmp_a.$$ ${TMPDIR:-/tmp}/cmp_b.$$ | awk -F'|' '$2==$3' | wc -l)  disagree: $(join -t'|' ${TMPDIR:-/tmp}/cmp_a.$$ ${TMPDIR:-/tmp}/cmp_b.$$ | awk -F'|' '$2!=$3' | wc -l)  SOL(indep): $(grep -c '|SOL' ${TMPDIR:-/tmp}/cmp_a.$$)"
join -t'|' ${TMPDIR:-/tmp}/cmp_a.$$ ${TMPDIR:-/tmp}/cmp_b.$$ | awk -F'|' '$2!=$3'
rm -f ${TMPDIR:-/tmp}/cmp_a.$$ ${TMPDIR:-/tmp}/cmp_b.$$
