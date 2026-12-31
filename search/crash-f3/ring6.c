/* Exhaustive crash checker for terminating ring exploration (FSYNC, phi = 1, no chirality,
   strong multiplicity, towers).  Generic in the number of robots K <= 8 and the rule table.

   usage: ring6 RULEFILE F nlo nhi "START"  [drop_rule]
     START = list of pos:colour, e.g. "-3:1 -2:2 -1:0 0:0 1:2 2:1"
   Guard (L,(X)S,R) matches a robot of colour X whose co-located robots are exactly S and whose
   neighbour multisets are L and R in either orientation; move -1 = towards L, +1 = towards R.
   A symmetric view with a moving rule: the adversary chooses the direction (branched).
   Crashes: any subset of correct robots within the budget, at any round, phase a (no action from
   this round on) or phase b (takes its new colour but does not move).
   Failure: a terminal state (no correct robot enabled) with an unvisited node, or a state that
   repeats on the DFS path (a cycle; a correct robot is enabled there).
   Prints: PASS/FAIL, states, terminal states, strict_bad (= terminal states where some crashed
   robot's view matches a rule), max rounds to termination, symmetric moving views, rule
   conflicts (a view matched by two rules with different actions).                          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXK 8
typedef struct { int L[3], X, S[3], R[3], nc, mv, line; } Rule;
static Rule rules[256]; static int nrules=0;
static int K, n, F;
static void ms(const char*s,int*v){v[0]=v[1]=v[2]=0; if(strcmp(s,"-")) for(;*s;s++) v[*s-'0']++;}
static void load(const char*fn,int drop){
  FILE*f=fopen(fn,"r"); if(!f){perror(fn);exit(1);} char line[512]; int idx=0;
  while(fgets(line,sizeof line,f)){
    if(line[0]=='#'||line[0]=='\n') continue;
    char L[16],X[16],S[16],R[16]; int nc,mv;
    if(sscanf(line,"%15s %15s %15s %15s %d %d",L,X,S,R,&nc,&mv)!=6) continue;
    idx++; if(idx==drop) continue;
    Rule r; ms(L,r.L); r.X=atoi(X); ms(S,r.S); ms(R,r.R); r.nc=nc; r.mv=mv; r.line=idx;
    rules[nrules++]=r;
  }
  fclose(f);
}
static int eq3(const int*a,const int*b){return a[0]==b[0]&&a[1]==b[1]&&a[2]==b[2];}
static long conflicts=0, symmoves=0;
static int act(const int*pos,const int*col,int i,int*nc,int*dp,int*rl){
  int own[3]={0,0,0},l[3]={0,0,0},r[3]={0,0,0}; int p=pos[i];
  for(int j=0;j<K;j++){
    if(pos[j]==p && j!=i) own[col[j]]++;
    if(pos[j]==(p+n-1)%n) l[col[j]]++;
    if(pos[j]==(p+1)%n) r[col[j]]++;
  }
  int cnt=0, first=-1;
  for(int k=0;k<nrules;k++){
    Rule*R=&rules[k]; if(R->X!=col[i]||!eq3(R->S,own)) continue;
    for(int o=0;o<2;o++){
      const int*a=o?r:l,*b=o?l:r;
      if(eq3(R->L,a)&&eq3(R->R,b)){
        int d=R->mv==0?0:(o==0?R->mv:-R->mv);
        int dup=0; for(int q=0;q<cnt;q++) if(nc[q]==R->nc&&dp[q]==d) dup=1;
        if(first>=0&&first!=k&&!(rules[first].nc==R->nc&&rules[first].mv==R->mv)) conflicts++;
        if(first<0) first=k;
        if(!dup){nc[cnt]=R->nc; dp[cnt]=d; rl[cnt]=R->line; cnt++;}
      }
    }
  }
  if(cnt>1) symmoves++;
  return cnt;
}
typedef struct { uint64_t a,b; int32_t st, dist; } Ent;
static Ent*H; static uint64_t HM; static long used_slots=0;
static Ent* look(uint64_t a,uint64_t b){
  uint64_t h=(a*0x9E3779B97F4A7C15ULL)^(b*0xC2B2AE3D27D4EB4FULL); h^=h>>29;
  for(uint64_t i=h&HM;;i=(i+1)&HM){
    if(H[i].st==0){H[i].a=a;H[i].b=b;return &H[i];}
    if(H[i].a==a&&H[i].b==b) return &H[i];
  }
}
/* visited set = one arc (start, length): robots move to adjacent nodes from a contiguous start */
typedef struct { int s, len; } Arc;
static int inarc(Arc v,int p){ return ((p-v.s+n)%n) < v.len; }
static Arc extend(Arc v,int p){
  if(v.len>=n||inarc(v,p)) return v;
  if(p==(v.s+n-1)%n){ v.s=p; v.len++; return v; }
  if(p==(v.s+v.len)%n){ v.len++; return v; }
  fprintf(stderr,"non-contiguous visit\n"); exit(2);
}
static void enc(const int*pos,const int*col,int alive,int bud,Arc v,uint64_t*a,uint64_t*b){
  uint64_t x=0; for(int i=0;i<K;i++) x=x*256+pos[i];
  uint64_t y=0; for(int i=0;i<K;i++) y=y*4+col[i];
  int arc = v.len>=n ? 0xFFFF : v.s*256+v.len;
  *a=x; *b=((y*256+alive)*4+bud)*65536+arc;
}
static long nstates=0, strictbad=0, terminals=0; static int failed=0, depth=0;
static int TP[20000][MAXK], TC[20000][MAXK], TA[20000];
static int verbose=1;
static void show(const int*pos,const int*col,int al){
  for(int p=0;p<n;p++){ int any=0; for(int i=0;i<K;i++) if(pos[i]==p){ printf("%s%d%s",any?",":"",col[i],(al>>i&1)?"":"*"); any=1;} if(!any)printf("."); printf(" ");} printf("\n"); }
static void fail(const char*why,const int*pos,const int*col,int al){
  if(failed) return; failed=1; printf("  FAIL %s n=%d\n",why,n);
  if(!verbose) return;
  int t0 = depth>60? depth-60:0;
  for(int t=t0;t<depth&&t<20000;t++){printf("   %4d ",t); show(TP[t],TC[t],TA[t]);}
  printf("   fin  "); show(pos,col,al);
}
static int dfs(const int*pos,const int*col,int alive,int bud,Arc vis){
  uint64_t ka,kb; enc(pos,col,alive,bud,vis,&ka,&kb);
  Ent*e=look(ka,kb);
  if(e->st==2) return e->dist;
  if(e->st==1){ fail("cycle",pos,col,alive); return -1; }
  if(++used_slots > (long)(HM*0.7)){ fprintf(stderr,"hash table full\n"); exit(3); }
  nstates++;
  int nopt[MAXK], NC[MAXK][4], DP[MAXK][4], RL[MAXK][4]; int enabled=0, crashedEn=0;
  for(int i=0;i<K;i++){ nopt[i]=act(pos,col,i,NC[i],DP[i],RL[i]);
    if(nopt[i]){ if(alive>>i&1) enabled++; else crashedEn++; } }
  if(!enabled){
    if(vis.len<n){ fail("unvisited",pos,col,alive); return -1; }
    terminals++; if(crashedEn) strictbad++;
    e->st=2; e->dist=0; return 0;
  }
  e->st=1;
  if(depth<20000){ memcpy(TP[depth],pos,sizeof(int)*K); memcpy(TC[depth],col,sizeof(int)*K); TA[depth]=alive; }
  depth++;
  int nch[MAXK]; for(int i=0;i<K;i++){
    if(!(alive>>i&1)) nch[i]=1;
    else if(nopt[i]==0) nch[i]=(bud>0)?2:1;
    else nch[i]=nopt[i]+((bud>0)?2:0);
  }
  int ch[MAXK]={0}; int best=0;
  for(;;){
    int usedc=0; int np[MAXK], nc[MAXK]; int nal=alive;
    for(int i=0;i<K;i++){
      np[i]=pos[i]; nc[i]=col[i];
      if(!(alive>>i&1)) continue;
      if(nopt[i]==0){ if(ch[i]==1){usedc++; nal&=~(1<<i);} continue; }
      if(ch[i]<nopt[i]){ nc[i]=NC[i][ch[i]]; np[i]=(pos[i]+DP[i][ch[i]]+n)%n; }
      else if(ch[i]==nopt[i]){ usedc++; nal&=~(1<<i); }
      else { usedc++; nal&=~(1<<i); nc[i]=NC[i][0]; }
    }
    if(usedc<=bud){
      Arc nv=vis; for(int i=0;i<K;i++) nv=extend(nv,np[i]);
      int d=dfs(np,nc,nal,bud-usedc,nv);
      if(d<0) return -1;
      if(d+1>best) best=d+1;
    }
    int i=0; while(i<K){ ch[i]++; if(ch[i]<nch[i]) break; ch[i]=0; i++; }
    if(i==K) break;
  }
  depth--;
  e=look(ka,kb); e->st=2; e->dist=best; return best;
}
int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage\n");return 1;}
  F=atoi(argv[2]); int lo=atoi(argv[3]), hi=atoi(argv[4]); int drop=argc>6?atoi(argv[6]):0;
  if(getenv("QUIET")) verbose=0;
  load(argv[1],drop);
  int sp[MAXK], sc[MAXK]; K=0; { char*s=strdup(argv[5]); for(char*t=strtok(s," ");t;t=strtok(NULL," ")){ sscanf(t,"%d:%d",&sp[K],&sc[K]); K++; } }
  int lg = getenv("LOGH")?atoi(getenv("LOGH")):24;
  HM=(1ULL<<lg)-1; H=calloc(HM+1,sizeof(Ent)); if(!H){perror("calloc");return 1;}
  for(n=lo;n<=hi;n++){
    memset(H,0,(HM+1)*sizeof(Ent)); used_slots=0; nstates=strictbad=terminals=symmoves=conflicts=0; failed=0; depth=0;
    int pos[MAXK],col[MAXK]; int mn=0; for(int i=0;i<K;i++) if(sp[i]<mn) mn=sp[i];
    Arc vis={0,0}; int first=1;
    for(int i=0;i<K;i++){pos[i]=((sp[i]%n)+n)%n; col[i]=sc[i];}
    /* initial arc: the start occupies a contiguous block */
    { int lo2=sp[0],hi2=sp[0]; for(int i=0;i<K;i++){ if(sp[i]<lo2)lo2=sp[i]; if(sp[i]>hi2)hi2=sp[i]; }
      vis.s=((lo2%n)+n)%n; vis.len=hi2-lo2+1; if(vis.len>n) vis.len=n; (void)first; (void)mn; }
    int d=dfs(pos,col,(1<<K)-1,F,vis);
    printf("n=%d F=%d %s states=%ld terminals=%ld strict_bad=%ld maxrounds=%d symmetric_moving_views=%ld conflicts=%ld\n",
      n,F,d>=0?"PASS":"FAIL",nstates,terminals,strictbad,d,symmoves,conflicts);
    fflush(stdout);
  }
  return 0;
}
