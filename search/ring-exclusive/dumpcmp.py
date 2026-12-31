import sys, subprocess, word5, itertools
for N in map(int, sys.argv[1:]):
    out = subprocess.run(["./word5","dump",str(N)],capture_output=True,text=True).stdout.split("\n")
    bad=0; cnt=0
    for line in out:
        if not line: continue
        a,b=line.split(":"); g=tuple(map(int,a.split()))
        mc=set(tuple(map(int,x.split(","))) for x in b.split())
        mp=set(word5.moves(g)); cnt+=1
        if mc!=mp: bad+=1; print(g,mc,mp) if bad<5 else None
    print(N,cnt,"mismatches",bad)
