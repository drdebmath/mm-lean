/* Independent referee checker for Lemma P (corridor pumping),
   proof/trees-known-n-every-n-closure.md.  Written without reference to pump.py.
   Generic port-graph simulator on the path  ell=0, v_1..v_L  (node i<L: port 0 -> i-1, port 1 -> i+1;
   tip L: port 0 -> L-1).  Moore robot: exit port lam(q) mod deg; new state delta(q, entry port, deg).
   Stops when it enters a final state.  Robot is placed at v_1 having just entered state q0.
   Outcome: exit (state when stepping from v_1 to ell) / halt / loop.
   Checks: for L,L' >= K+2, L = L' mod lcm(1..K)  => same outcome.  Also records the largest L
   (any L >= 1) at which Out_L != Out_{L + j Lam} for some j in 1..3 (threshold probe).
   Also checks the stronger claim that the halt position, measured from ell before the first tip
   visit and from the tip after it, is periodic too.
   Usage: pumpcheck K exhaustive|random [nrobots seed]                                         */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int K, LAM;
static int par[16], d02[16], d12[16], d01[16], fin[16];
static unsigned char seen[4096*16];
static unsigned long long rs=88172645463325252ULL;
static unsigned long long xr(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int lcm_upto(int k){int r=1;for(int i=2;i<=k;i++){int a=r,b=i;while(b){int t=a%b;a=b;b=t;}r=r/a*i;}return r;}
/* returns code: 0..K-1 exit state; K halt; K+1 loop.  *hp = halt position code */
static int outcome(int q0,int L,int *hp){
  int deg[4096]; /* deg of node i */
  for(int i=0;i<=L;i++) deg[i]=(i==L)?1:2;
  memset(seen,0,(size_t)(L+1)*K);
  int pos=1,q=q0,tip=(L==1);
  *hp=0;
  if(fin[q]){*hp=(tip? 100000+ (L-pos) : pos);return K;}
  for(;;){
    if(seen[pos*K+q]) return K+1;
    seen[pos*K+q]=1;
    int d=deg[pos];
    int port=(pos==L)?0:(par[q]%d);
    int nxt=(port==0)?pos-1:pos+1;
    if(nxt==0) return q;                 /* steps to ell: exit, record state before arrival */
    int entry=(nxt<pos)?1:0;             /* at nxt: port 0 -> nxt-1, port 1 -> nxt+1 */
    int nd=deg[nxt];
    int nq;
    if(nd==1) nq=d01[q];                 /* entry port 0 at the tip */
    else nq=entry?d12[q]:d02[q];
    pos=nxt;q=nq;
    if(pos==L) tip=1;
    if(fin[q]){*hp=(tip?100000+(L-pos):pos);return K;}
  }
}
static long long viol=0,hviol=0,robots=0; static int worst=0;
static void check(void){
  robots++;
  for(int q0=0;q0<K;q0++){
    int maxL=K+2+3*LAM;
    static int out[4096],hp[4096];
    int top=maxL+3*LAM;
    if(top>=4000) top=3999;
    for(int L=1;L<=top;L++) out[L]=outcome(q0,L,&hp[L]);
    for(int L=K+2;L<maxL && L+LAM<=top;L++){
      if(out[L]!=out[L+LAM]) viol++;
      else if(out[L]==K && hp[L]!=hp[L+LAM]) hviol++;
    }
    for(int L=1;L<=K+2+LAM;L++) for(int j=1;j<=3 && L+j*LAM<=top;j++)
      if(out[L]!=out[L+j*LAM]){ if(L>worst) worst=L; break; }
  }
}
int main(int argc,char**argv){
  K=atoi(argv[1]); LAM=lcm_upto(K); if(getenv("LAMOVR")) LAM=atoi(getenv("LAMOVR"));
  if(!strcmp(argv[2],"exhaustive")){
    long long nf=1; for(int i=0;i<K;i++) nf*=K;
    for(int pm=0;pm<(1<<K);pm++) for(long long a=0;a<nf;a++) for(long long b=0;b<nf;b++) for(long long c=0;c<nf;c++)
    for(int fm=0;fm<(1<<K);fm++){
      long long x=a,y=b,z=c;
      for(int i=0;i<K;i++){par[i]=(pm>>i)&1;d02[i]=x%K;x/=K;d12[i]=y%K;y/=K;d01[i]=z%K;z/=K;fin[i]=(fm>>i)&1;}
      check();
    }
  } else {
    long long N=atoll(argv[3]); rs^=(unsigned long long)atoll(argv[4])*2654435761ULL;
    for(long long r=0;r<N;r++){
      for(int i=0;i<K;i++){par[i]=xr()&1;d02[i]=xr()%K;d12[i]=xr()%K;d01[i]=xr()%K;fin[i]=(xr()%10)==0;}
      if(!strcmp(argv[2],"perm")){ /* d02, d12 random permutations: long orbits, varied drift */
        int a[16],b[16]; for(int i=0;i<K;i++){a[i]=i;b[i]=i;}
        for(int i=K-1;i>0;i--){int j=xr()%(i+1),t=a[i];a[i]=a[j];a[j]=t; j=xr()%(i+1);t=b[i];b[i]=b[j];b[j]=t;}
        for(int i=0;i<K;i++){d02[i]=a[i];d12[i]=b[i];fin[i]=(xr()%(4*K))==0;}
      }
      check();
    }
  }
  printf("K=%d Lam=%d robots=%lld outcome-violations=%lld haltpos-violations=%lld largest-nonperiodic-L=%d (claimed threshold K+2=%d)\n",
    K,LAM,robots,viol,hviol,worst,K+2);
  return 0;
}
