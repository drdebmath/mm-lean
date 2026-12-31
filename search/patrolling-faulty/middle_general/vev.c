/* Exact evaluator of the virtual-robot relaxation of the middle lemma (r = 2 tokens, K visitors).
   Each lane is a periodic 1-Lipschitz path in [0,1], given by breakpoints (t_j, x_j), j=0..n-1,
   over one period [0,P), with t_0 = 0 and the piece from (t_{n-1},x_{n-1}) to (P, x_0).
   A segment of a lane is a maximal piece between touches of {0,1}; every segment of every period
   is a distinct visitor.  For a point b, mu_b = sup_t (time until K distinct segments have
   visited b in (t, t+T]); the sup is attained at t = a visit time.  Returns max over the b given. */
#include <stdlib.h>
#include <math.h>
#include <string.h>

typedef struct { double t; long seg; } Visit;
static int cmpv(const void*a,const void*b){double d=((Visit*)a)->t-((Visit*)b)->t;return d<0?-1:d>0?1:0;}

static int lane_visits(int n,const double*t,const double*x,double P,double b,int lane,
                       int p0,int p1,Visit*out,int cap){
  /* touches: breakpoints with x in {0,1} */
  int ntouch=0; for(int j=0;j<n;j++) if(x[j]<=1e-12||x[j]>=1-1e-12) ntouch++;
  int c=0;
  for(int p=p0;p<=p1;p++){
    int local=0;
    for(int j=0;j<n;j++){
      double ta=t[j], xa=x[j];
      if(xa<=1e-12||xa>=1-1e-12) local++;
      double tb=(j+1<n)?t[j+1]:P, xb=(j+1<n)?x[j+1]:x[0];
      if(fabs(xb-xa)<1e-15) continue;
      double lo=xa<xb?xa:xb, hi=xa<xb?xb:xa;
      if(b<lo||b>hi) continue;
      double tv=ta+(b-xa)/(xb-xa)*(tb-ta);
      long gid = ntouch? (long)p*ntouch+local : 0;
      if(c<cap){ out[c].t=tv+p*P; out[c].seg=gid*2+lane; c++; }
    }
  }
  return c;
}

/* returns max_b mu_b ; argb receives the worst b */
double eval2(int n1,const double*t1,const double*x1,int n2,const double*t2,const double*x2,
             double P,int K,int nb,const double*bs,double cap_mu,double*argb,double*perb){
  int span=(int)ceil(cap_mu/P)+2;
  int cap=(n1+n2)*(2*span+4)+16;
  Visit*v=malloc(sizeof(Visit)*cap);
  double best=0; double bb=-1;
  for(int ib=0;ib<nb;ib++){
    double b=bs[ib];
    int c=lane_visits(n1,t1,x1,P,b,0,-1,span,v,cap);
    c+=lane_visits(n2,t2,x2,P,b,1,-1,span,v+c,cap-c);
    qsort(v,c,sizeof(Visit),cmpv);
    double mub=0;
    for(int i=0;i<c;i++){
      if(v[i].t<0||v[i].t>=P) continue;
      long seen[64]; int ns=0; double res=cap_mu*2;
      for(int j=i+1;j<c;j++){
        if(v[j].t<=v[i].t+1e-13) continue;
        int dup=0; for(int s=0;s<ns;s++) if(seen[s]==v[j].seg){dup=1;break;}
        if(dup) continue;
        seen[ns++]=v[j].seg;
        if(ns==K){res=v[j].t-v[i].t;break;}
        if(v[j].t-v[i].t>cap_mu) break;
      }
      if(ns<K) res=cap_mu*2;
      if(res>mub) mub=res;
    }
    if(c==0) mub=cap_mu*2;
    if(perb) perb[ib]=mub;
    if(mub>best){best=mub;bb=b;}
  }
  free(v);
  if(argb)*argb=bb;
  return best;
}
