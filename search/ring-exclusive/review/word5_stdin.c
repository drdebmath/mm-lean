/* C port of word5.py (five-robot algorithm on gap words) and the n-uniformity check.
   Mode "dump N": print, for every word with sum N, the canonical successor classes (for
   cross-checking against word5.py).  Mode "compressed": enumerate the compressed family
   (smallest value <= 9, consecutive distinct values differ by 1..13) and check, for every
   word with sum >= 7 that is not constant:
     (a) the rule is well defined (no ambiguous completion, R3 precondition, a mover exists,
         every move goes to an empty node, i.e. no negative gap);
     (b) T-shapes: each single twin move yields a word whose only enabled move is the other
         twin's same move (ASYNC completion);
     (c) every enabled set is a single robot, a symmetric axis robot, or a T-twin pair;
     (d) local progress: following moves, within <= 6 steps reach L or a larger max gap
         (block: reach L within 6 steps); report max steps. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define K 5
typedef struct { int r, d; } Mv;
static const int LS[5][4] = {{0,0,0,2},{0,0,1,1},{0,0,1,2},{0,1,0,2},{1,0,0,2}};
static const int LM[5] = {3,4,2,1,0};
static int md(int a){ return ((a%K)+K)%K; }
static void view(const int*g,int i,int d,int*v){ for(int j=0;j<K;j++) v[j]= d==1? g[md(i+j)] : g[md(i-1-j)]; }
static int cmpv(const int*a,const int*b,int len){ for(int j=0;j<len;j++){ if(a[j]<b[j])return -1; if(a[j]>b[j])return 1;} return 0; }
static int mv(const int*g,int i,int d,int*o){ memcpy(o,g,sizeof(int)*K); if(d==1){o[md(i)]--;o[md(i-1)]++;} else {o[md(i-1)]--;o[md(i)]++;} for(int j=0;j<K;j++) if(o[j]<0) return 0; return 1; }
static int axis(const int*g){ int a[K],b[K]; for(int i=0;i<K;i++){ view(g,i,1,a); view(g,i,-1,b); if(!cmpv(a,b,K)) return i;} return -1; }
static int Lidx(const int*h){ for(int s=0;s<5;s++) if(!cmpv(h,LS[s],4)) return s; return -1; }
static int ERR=0;
/* returns number of moves, writes them; type: 0 single,1 axis,2 Tpair,3 block pair */
static int moves(const int*g, Mv*out, int*type){
  int a=axis(g);
  if(a>=0){
    if(g[a]>=1){ out[0]=(Mv){a,1}; out[1]=(Mv){a,-1}; *type=1; return 2; }
    if(g[md(a+1)]>=1){ out[0]=(Mv){md(a+1),1}; out[1]=(Mv){md(a-1),-1}; *type=2; return 2; }
    out[0]=(Mv){md(a+2),1}; out[1]=(Mv){md(a-2),-1}; *type=3; return 2;
  }
  *type=0;
  int nf=0; Mv f[4];
  for(int i=0;i<K;i++) for(int d=1;d>=-1;d-=2){
    int v1[K],v2[K]; view(g,i,d,v1); view(g,i,-d,v2);
    if(v1[0]==1 && v2[0]==0){
      int T[K]; if(!mv(g,md(i+d),-d,T)) continue;
      if(axis(T)==i){ Mv m={md(i-d),-d}; int dup=0; for(int k=0;k<nf;k++) if(f[k].r==m.r&&f[k].d==m.d) dup=1; if(!dup) f[nf++]=m; }
    }
  }
  if(nf>1){ ERR|=1; }
  if(nf){ out[0]=f[0]; return 1; }
  int M=0,cnt=0,m=0; for(int j=0;j<K;j++){ if(g[j]>M){M=g[j];} }
  for(int j=0;j<K;j++) if(g[j]==M){cnt++; m=j;}
  if(cnt==1){
    int hf[4],hb[4],h[4],chain[5],d;
    for(int j=0;j<4;j++){ hf[j]=g[md(m+1+j)]; hb[j]=g[md(m-1-j)]; }
    if(cmpv(hf,hb,4)<=0){ d=1; memcpy(h,hf,sizeof h); for(int j=0;j<5;j++) chain[j]=md(m+1+j); }
    else { d=-1; memcpy(h,hb,sizeof h); for(int j=0;j<5;j++) chain[j]=md(m-j); }
    int hr[4]; for(int j=0;j<4;j++) hr[j]=h[3-j];
    int s=Lidx(h); if(s>=0){ out[0]=(Mv){chain[LM[s]],d}; return 1; }
    s=Lidx(hr); if(s>=0){ out[0]=(Mv){chain[4-LM[s]],-d}; return 1; }
    if(h[0]==0&&h[1]==0&&h[2]==0&&h[3]==1){ out[0]=(Mv){chain[0],-d}; return 1; }
    if(h[0]>=1){ out[0]=(Mv){chain[0],d}; return 1; }
    if(h[3]>=1){ out[0]=(Mv){chain[4],-d}; return 1; }
    if(!(h[1]<h[2])) ERR|=2;
    out[0]=(Mv){chain[3],-d}; return 1;
  }
  int best=0, bk[K], bi=-1, bd=0;
  for(int i=0;i<K;i++) for(int d=1;d>=-1;d-=2){
    int v1[K],v2[K]; view(g,i,d,v1); view(g,i,-d,v2);
    if(v1[0]==M && v2[0]>=1){ if(!best || cmpv(v1,bk,K)<0){ best=1; memcpy(bk,v1,sizeof bk); bi=i; bd=-d; } }
  }
  if(!best){ ERR|=4; return 0; }
  out[0]=(Mv){bi,bd}; return 1;
}
static void canon(const int*g,int*c){ int best[K]; int first=1;
  for(int s=0;s<K;s++) for(int r=0;r<2;r++){ int w[K]; for(int j=0;j<K;j++) w[j]= r? g[md(s-j)] : g[md(s+j)]; if(first||cmpv(w,best,K)<0){memcpy(best,w,sizeof best); first=0;} }
  memcpy(c,best,sizeof best); }
static int legit(const int*g){ int M=0,cnt=0,m=0; for(int j=0;j<K;j++) if(g[j]>M)M=g[j]; for(int j=0;j<K;j++) if(g[j]==M){cnt++;m=j;}
  if(cnt!=1) return 0; int h[4],hr[4]; for(int j=0;j<4;j++){h[j]=g[md(m+1+j)];} for(int j=0;j<4;j++) hr[j]=h[3-j]; return Lidx(h)>=0||Lidx(hr)>=0; }
static int maxg(const int*g){ int M=0; for(int j=0;j<K;j++) if(g[j]>M)M=g[j]; return M; }
static long nchecked=0, nlegit=0; static int worst=0; static int wg[K];
static void check(const int*g){
  int N=0, allsame=1; for(int j=0;j<K;j++){ N+=g[j]; if(g[j]!=g[0]) allsame=0; }
  if(N<7||allsame) return;
  nchecked++;
  Mv m[4]; int type; ERR=0; int k=moves(g,m,&type);
  if(ERR||k==0){ printf("ERR %d at",ERR); for(int j=0;j<K;j++) printf(" %d",g[j]); printf("\n"); exit(1);} 
  int o[K];
  for(int t=0;t<k;t++) if(!mv(g,m[t].r,m[t].d,o)){ printf("negative gap\n"); exit(1);} 
  if(type==2||type==3){ /* each single twin move: intermediate must enable exactly the other twin's same move */
    for(int t=0;t<2;t++){ int I[K]; mv(g,m[t].r,m[t].d,I); Mv m2[4]; int ty2; ERR=0; int k2=moves(I,m2,&ty2);
      Mv want=m[1-t];
      if(ERR||k2!=1||ty2!=0||m2[0].r!=want.r||m2[0].d!=want.d){ printf("completion fails at"); for(int j=0;j<K;j++) printf(" %d",g[j]); printf("\n"); exit(1);} }
  }
  /* local progress */
  if(legit(g)){ /* crawl: single mover, successor legit, and the move is the L_MOVER robot going forward */
    if(type!=0||k!=1){ printf("legit not single mover\n"); exit(1);} 
    mv(g,m[0].r,m[0].d,o); if(!legit(o)){ printf("crawl leaves L\n"); exit(1);} 
    /* check the moved robot is the crawl robot: recompute from the chain */
    int M=maxg(g),mi=0; for(int j=0;j<K;j++) if(g[j]==M) mi=j;
    int hf[4],hb[4]; for(int j=0;j<4;j++){hf[j]=g[md(mi+1+j)]; hb[j]=g[md(mi-1-j)];}
    int sf=Lidx(hf), sb=Lidx(hb), ok=0;
    if(sf>=0 && m[0].r==md(mi+1+LM[sf]) && m[0].d==1) ok=1;
    if(sb>=0 && m[0].r==md(mi-LM[sb]) && m[0].d==-1) ok=1;
    if(!ok){ printf("legit move is not the crawl move at"); for(int j=0;j<K;j++) printf(" %d",g[j]); printf("\n"); exit(1);} 
    nlegit++; return; }
  int isblock=0; { int z=0; for(int j=0;j<K;j++) if(g[j]==0) z++; isblock=(z==4); }
  int M0=maxg(g); int cur[K]; memcpy(cur,g,sizeof cur);
  for(int s=1;s<=7;s++){
    Mv mm[4]; int ty; ERR=0; int kk=moves(cur,mm,&ty); if(ERR||!kk){printf("err in path\n");exit(1);} 
    int nx[K]; mv(cur,mm[0].r,mm[0].d,nx); memcpy(cur,nx,sizeof cur);
    if(legit(cur) || (!isblock && maxg(cur)>M0)){ if(s>worst){worst=s; memcpy(wg,g,sizeof wg);} return; }
  }
  printf("no progress within 7 steps at"); for(int j=0;j<K;j++) printf(" %d",g[j]); printf("\n"); exit(1);
}
int main(int argc,char**argv){
  if(argc>1 && !strcmp(argv[1],"stdin")){ int g[K];
    while(scanf("%d %d %d %d %d",&g[0],&g[1],&g[2],&g[3],&g[4])==5){ Mv m[4]; int ty; ERR=0; int k=moves(g,m,&ty);
      printf("%d %d %d %d %d :",g[0],g[1],g[2],g[3],g[4]); for(int t=0;t<k;t++) printf(" %d,%d",m[t].r,m[t].d); printf("\n"); }
    return 0; }
  if(argc>2 && !strcmp(argv[1],"dump")){
    int N=atoi(argv[2]); int g[K];
    for(g[0]=0;g[0]<=N;g[0]++) for(g[1]=0;g[0]+g[1]<=N;g[1]++) for(g[2]=0;g[0]+g[1]+g[2]<=N;g[2]++) for(g[3]=0;g[0]+g[1]+g[2]+g[3]<=N;g[3]++){
      g[4]=N-g[0]-g[1]-g[2]-g[3]; int allsame=1; for(int j=0;j<K;j++) if(g[j]!=g[0]) allsame=0; if(allsame) continue;
      Mv m[4]; int ty; ERR=0; int k=moves(g,m,&ty);
      printf("%d %d %d %d %d :",g[0],g[1],g[2],g[3],g[4]); for(int t=0;t<k;t++) printf(" %d,%d",m[t].r,m[t].d); printf("\n"); }
    return 0;
  }
  /* compressed family */
  int VMAX0=9, DMAX=13;
  int vals[K]; int g[K];
  for(int m=1;m<=5;m++){
    int diffs[4];
    long total=1; for(int j=0;j<m-1;j++) total*=DMAX;
    for(int v1=0;v1<=VMAX0;v1++) for(long code=0;code<total;code++){
      long c=code; vals[0]=v1; for(int j=1;j<m;j++){ diffs[j-1]=1+c%DMAX; c/=DMAX; vals[j]=vals[j-1]+diffs[j-1]; }
      /* all surjective maps positions -> m values */
      int p[K]; long np=1; for(int j=0;j<K;j++) np*=m;
      for(long pc=0;pc<np;pc++){ long q=pc; int used=0; for(int j=0;j<K;j++){ p[j]=q%m; q/=m; used|=1<<p[j]; }
        if(used!=(1<<m)-1) continue;
        for(int j=0;j<K;j++) g[j]=vals[p[j]];
        check(g); }
    }
  }
  printf("legit words %ld; ",nlegit); printf("checked %ld words; max steps to progress %d (at %d %d %d %d %d)\n",nchecked,worst,wg[0],wg[1],wg[2],wg[3],wg[4]);
  return 0;
}
