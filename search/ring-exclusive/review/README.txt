Referee's scripts for proof/ring-exclusive-multiple-3-review.md.
rule.py      Crawl-5 re-implemented from the report's text only (Section 4.2).
mc.py        explicit ASYNC (CORDA, instantaneous moves) model check:  python mc.py 11 12 13 ...
             mc_out_26_39.txt holds the output for n = 26..39.
word5_caps.c the authors' word5.c with caps VM, DM and step bound SMAX as macros:
             cc -O2 -DVM=9 -DDM=13 -DSMAX=6 -o w5_6 word5_caps.c && ./w5_6 compressed
             cc -O2 -DVM=11 -DDM=16 -DSMAX=6 -o w5_big word5_caps.c && ./w5_big compressed
word5_stdin.c the authors' rule with a mode reading gap words from stdin (cc -O2 -o w5s word5_stdin.c).
cmp_c.py     rule.py vs word5.c "dump N" on all words of sum N (needs ./w5 = cc -O2 -o w5 ../word5.c).
cmp_rand.py  rule.py vs word5.c on 200,000 random words of the compressed family (needs ./w5s).
