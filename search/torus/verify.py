import sys, ast
from search import *
sh = ast.literal_eval(sys.argv[1]); rules = ast.literal_eval(sys.argv[2])
lo,hi = int(sys.argv[3]), int(sys.argv[4])
for C in range(lo,hi+1):
    row=[]
    for R in range(lo,hi+1):
        T=Torus(C,R); ok,why=check_explore(T,place(T,sh),rules)
        row.append('ok' if ok else why.split()[0][:4])
    print(C, ' '.join('%5s'%x for x in row))
