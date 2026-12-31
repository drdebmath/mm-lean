/* Independent referee evaluator (written from scratch).
   Events: visit times of level b, sorted, with segment ids.
   For every start index i with t[i] in [lo,hi): window (t[i], t[i]+L];
   returns max over starts of (time of K-th distinct segment's first visit after t[i]) - t[i].
   Returns 1e18 if the horizon runs out. */
#include <stdlib.h>
double kth_span(int n, const double *t, const long *seg, int K, double lo, double hi){
  double best = 0.0; long seen[64]; int nstart=0;
  for(int i=0;i<n;i++){
    if(t[i]<lo || t[i]>=hi) continue; nstart++;
    int j=i; while(j<n && t[j]<=t[i]) j++;
    int c=0; double got=-1;
    for(;j<n;j++){
      int dup=0; for(int q=0;q<c;q++) if(seen[q]==seg[j]){dup=1;break;}
      if(dup) continue;
      seen[c++]=seg[j];
      if(c==K){got=t[j];break;}
    }
    if(got<0) return 1e18;
    if(got-t[i]>best) best=got-t[i];
  }
  if(nstart==0) return 1e18;
  return best;
}
