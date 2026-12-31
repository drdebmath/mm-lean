/* Independent referee checker for CAT3 (proof/crash-terminating-f2.md, rule table of Sec. 4.1).
   Written from the report's text; does not use rules.py or ring.py.

   Model: ring of n nodes, FSYNC, phi = 1, strong multiplicity, no chirality.
   A guard (L,(X)S,R) matches a robot of colour X whose co-located robots are exactly S and whose
   neighbour multisets are (L,R) in either orientation.  Move -1 = towards L, +1 = towards R.
   If both orientations match with a moving rule, the adversary picks the direction (branched).
   A view matching two different rules with different actions is reported as a conflict.
   Crashes: any subset of correct robots, within the budget, at any round, in phase a (no action
   from this round on) or phase b (takes the new colour, does not move).
   Failure: terminal (no correct robot enabled) with an unvisited node, or a cycle on the DFS path
   (necessarily with a correct robot enabled).
   Reports: number of states, terminal states where a crashed robot is enabled (strict reading),
   and the maximal number of rounds until termination (longest path).

   usage: refring F nlo nhi [drop_rule] [startvariant]
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define K 5
typedef struct { int L[3], X, S[3], R[3], nc, mv; } Rule;
/* multisets as count vectors over colours 0,1,2 */
#define MS(a,b,c) {a,b,c}
static Rule rules[64]; static int nrules = 0;
static void add(int l0,int l1,int l2,int X,int s0,int s1,int s2,int r0,int r1,int r2,int nc,int mv){
  Rule r={{l0,l1,l2},X,{s0,s1,s2},{r0,r1,r2},nc,mv}; rules[nrules++]=r; }
/* helper: build count vector from up to 3 colours, -1 = none */
static void cv(int *v,int a,int b,int c){v[0]=v[1]=v[2]=0; if(a>=0)v[a]++; if(b>=0)v[b]++; if(c>=0)v[c]++;}
static void R_(const char*Ls,int X,const char*Ss,const char*Rs,int nc,int mv){
  Rule r; memset(&r,0,sizeof r);
  for(const char*p=Ls;*p;p++) r.L[*p-'0']++;
  for(const char*p=Ss;*p;p++) r.S[*p-'0']++;
  for(const char*p=Rs;*p;p++) r.R[*p-'0']++;
  r.X=X; r.nc=nc; r.mv=mv; rules[nrules++]=r; }

static void build(int drop){
  /* # guard (L,(X)S,R) -> colour, move   ('' = empty, mv: 0 stay, -1 towards L, +1 towards R) */
  const struct {const char*L; int X; const char*S; const char*R; int nc, mv;} T[30] = {
   {"",0,"1","2",1,0},      /* 1 */
   {"",1,"0","2",2,+1},     /* 2 */
   {"",2,"","01",0,0},      /* 3 */
   {"",1,"","02",0,0},      /* 4 */
   {"",0,"2","1",1,-1},     /* 5 */
   {"",0,"","2",0,+1},      /* 6 */
   {"0",2,"","1",1,0},      /* 7 */
   {"",1,"","2",2,0},       /* 8 */
   {"",2,"","0",2,-1},      /* 9 */
   {"",0,"","02",0,+1},     /* 10 */
   {"",2,"0","0",2,-1},     /* 11 */
   {"",0,"0","2",0,+1},     /* 12 */
   {"0",0,"","2",0,+1},     /* 13 */
   {"",1,"1","0",0,+1},     /* 14 */
   {"",0,"","11",2,-1},     /* 15 */
   {"1",0,"","2",0,+1},     /* 16 */
   {"",1,"2","0",0,0},      /* 17 */
   {"",0,"","12",2,0},      /* 18 */
   {"",2,"2","1",0,-1},     /* 19 */
   {"",1,"","22",1,+1},     /* 20 */
   {"1",2,"","1",0,0},      /* 21 */
   {"",0,"2","2",1,+1},     /* 22 */
   {"",2,"","02",1,-1},     /* 23 */
   {"1",1,"","2",0,-1},     /* 24 */
   {"",1,"","1",2,-1},      /* 25 */
   {"",2,"1","0",0,-1},     /* 26 */
   {"",2,"","1",1,+1},      /* 27 */
   {"0",1,"","2",0,0},      /* 28 */
   {"",1,"0","0",2,-1},     /* 29 */
   {"",1,"0","1",2,+1},     /* 30 */
  };
  for(int i=0;i<30;i++) if(i+1!=drop) R_(T[i].L,T[i].X,T[i].S,T[i].R,T[i].nc,T[i].mv);
}

static int eq3(const int*a,const int*b){return a[0]==b[0]&&a[1]==b[1]&&a[2]==b[2];}

static int n, F;
/* action of robot: returns number of options (0 = not enabled), fills nc[], dpos[] */
static long conflicts=0;
static int act(const int*pos,const int*col,int i,int*nc,int*dp){
  int own[3]={0,0,0},l[3]={0,0,0},r[3]={0,0,0}; int p=pos[i];
  for(int j=0;j<K;j++){
    if(pos[j]==p && j!=i) own[col[j]]++;
    if(pos[j]==(p+n-1)%n) l[col[j]]++;
    if(pos[j]==(p+1)%n) r[col[j]]++;
  }
  int cnt=0; int firstrule=-1;
  for(int k=0;k<nrules;k++){
    Rule*R=&rules[k]; if(R->X!=col[i]||!eq3(R->S,own)) continue;
    for(int o=0;o<2;o++){
      const int*a=o?r:l,*b=o?l:r; /* a = side considered "L" */
      if(eq3(R->L,a)&&eq3(R->R,b)){
        int d = R->mv==0?0:(o==0? R->mv : -R->mv); /* o=0: L is p-1 */
        /* dedupe */
        int dup=0; for(int q=0;q<cnt;q++) if(nc[q]==R->nc&&dp[q]==d) dup=1;
        if(firstrule>=0 && firstrule!=k){ conflicts++; }
        if(firstrule<0) firstrule=k;
        if(!dup){nc[cnt]=R->nc; dp[cnt]=d; cnt++;}
      }
    }
  }
  return cnt;
}

/* hash table */
typedef struct { uint64_t a,b; int32_t st; int32_t dist; } Ent;
static Ent *H; static uint64_t HM;
static Ent* look(uint64_t a,uint64_t b){
  uint64_t h=(a*0x9E3779B97F4A7C15ULL)^(b*0xC2B2AE3D27D4EB4FULL); h^=h>>29;
  for(uint64_t i=h&HM;;i=(i+1)&HM){
    if(H[i].st==0){H[i].a=a;H[i].b=b;return &H[i];}
    if(H[i].a==a&&H[i].b==b) return &H[i];
  }
}
static long nstates=0, strictbad=0, terminals=0, symmoves=0; static int failed=0;
static int maxdepth=0;
typedef struct { uint64_t w[4]; } VS;
static int vget(const VS*v,int p){return v->w[p>>6]>>(p&63)&1;}
static void vset(VS*v,int p){v->w[p>>6]|=1ULL<<(p&63);}
static int vcount(const VS*v){int c=0; for(int p=0;p<n;p++) c+=vget(v,p); return c;}
static long noncontig=0;
/* arc code: (first node of the arc, length); asserts the visited set is one arc */
static uint64_t arccode(const VS*v){ int c=vcount(v); if(c==n) return 0xFFFF;
  int s=-1; for(int p=0;p<n;p++) if(vget(v,p)&&!vget(v,(p+n-1)%n)){ if(s>=0) noncontig++; s=p; }
  return (uint64_t)s*256+c; }
static void enc(const int*pos,const int*col,int alive,int bud,const VS*vis,uint64_t*a,uint64_t*b){
  uint64_t x=0; for(int i=0;i<K;i++){x=x*256+pos[i];} for(int i=0;i<K;i++){x=x*4+col[i];}
  *a=x; *b=((uint64_t)alive*4+bud)*65536+arccode(vis); }

static int trace_pos[4000][K], trace_col[4000][K], trace_al[4000]; static int depth=0;
static void show(const int*pos,const int*col,int al){
  for(int p=0;p<n;p++){ int any=0; for(int i=0;i<K;i++) if(pos[i]==p){ printf("%s%c%d%s",any?",":"","ABbmf"[i],col[i],(al>>i&1)?"":"*"); any=1;} if(!any)printf("."); printf(" ");} printf("\n"); }
static void fail(const char*why,const int*pos,const int*col,int al){
  if(failed) return; failed=1; printf("  FAIL %s n=%d\n",why,n);
  for(int t=0;t<depth;t++){printf("   %3d ",t); show(trace_pos[t],trace_col[t],trace_al[t]);}
  printf("   fin "); show(pos,col,al);
}

static int full;
/* returns dist to termination, -1 on failure */
static int dfs(const int*pos,const int*col,int alive,int bud,const VS*vis){
  uint64_t ka,kb; enc(pos,col,alive,bud,vis,&ka,&kb);
  Ent*e=look(ka,kb);
  if(e->st==2) return e->dist;
  if(e->st==1){ fail("cycle",pos,col,alive); return -1; }
  nstates++;
  int nopt[K], NC[K][4], DP[K][4]; int enabled=0, crashedEn=0;
  for(int i=0;i<K;i++){ nopt[i]=act(pos,col,i,NC[i],DP[i]);
    if(nopt[i]>1) symmoves++;
    if(nopt[i]){ if(alive>>i&1) enabled++; else crashedEn++; } }
  if(!enabled){
    if(vcount(vis)!=n){ fail("unvisited",pos,col,alive); return -1; }
    terminals++; if(crashedEn) strictbad++;
    e->st=2; e->dist=0; return 0;
  }
  e->st=1;
  if(depth<4000){ memcpy(trace_pos[depth],pos,sizeof(int)*K); memcpy(trace_col[depth],col,sizeof(int)*K); trace_al[depth]=alive; }
  depth++;
  /* per robot choice index: 0..nopt-1 = act with option; nopt = crash a; nopt+1 = crash b (only if enabled) */
  int nch[K]; for(int i=0;i<K;i++){
    if(!(alive>>i&1)) nch[i]=1;            /* crashed: nothing */
    else if(nopt[i]==0) nch[i]=(bud>0)?2:1; /* idle: stay or crash */
    else nch[i]=nopt[i]+((bud>0)?2:0);
  }
  int ch[K]={0}; int best=0;
  for(;;){
    /* evaluate */
    int used=0, ok=1; int np[K], nc[K]; int nal=alive;
    for(int i=0;i<K;i++){
      np[i]=pos[i]; nc[i]=col[i];
      if(!(alive>>i&1)) continue;
      if(nopt[i]==0){ if(ch[i]==1){used++; nal&=~(1<<i);} continue; }
      if(ch[i]<nopt[i]){ nc[i]=NC[i][ch[i]]; np[i]=(pos[i]+DP[i][ch[i]]+n)%n; }
      else if(ch[i]==nopt[i]){ used++; nal&=~(1<<i); }               /* phase a */
      else { used++; nal&=~(1<<i); nc[i]=NC[i][0]; }                  /* phase b: new colour, no move */
    }
    if(used<=bud){
      VS nv=*vis; for(int i=0;i<K;i++) vset(&nv,np[i]);
      int d=dfs(np,nc,nal,bud-used,&nv);
      if(d<0) return -1;
      if(d+1>best) best=d+1;
    }
    (void)ok;
    int i=0; while(i<K){ ch[i]++; if(ch[i]<nch[i]) break; ch[i]=0; i++; }
    if(i==K) break;
  }
  depth--;
  e=look(ka,kb); e->st=2; e->dist=best; return best;
}

int main(int argc,char**argv){
  F=atoi(argv[1]); int lo=atoi(argv[2]), hi=atoi(argv[3]); int drop=argc>4?atoi(argv[4]):0;
  build(drop);
  HM=(1ULL<<24)-1; H=calloc(HM+1,sizeof(Ent));
  /* start: [-2:2][-1:0][0:0][1:2][2:1]; robots A leader, A follower, B back, B mid, B front */
  int sp[K]={-2,-1,0,1,2}, sc[K]={2,0,0,2,1};
  for(n=lo;n<=hi;n++){
    memset(H,0,(HM+1)*sizeof(Ent)); nstates=strictbad=terminals=symmoves=conflicts=0; failed=0; depth=0;
    int pos[K],col[K]; VS vis; memset(&vis,0,sizeof vis); for(int i=0;i<K;i++){pos[i]=(sp[i]+n)%n; col[i]=sc[i]; vset(&vis,pos[i]);}
    noncontig=0; int d=dfs(pos,col,(1<<K)-1,F,&vis);
    printf("n=%d F=%d %s states=%ld terminals=%ld strict_bad=%ld maxrounds=%d symmetric_moving_views=%ld conflicts=%ld noncontig=%ld\n",
      n,F,d>=0?"PASS":"FAIL",nstates,terminals,strictbad,d,symmoves,conflicts,noncontig);
    fflush(stdout);
  }
  return 0;
}
