/* Idle time of a zigzag strategy with f faulty robots on the segment [0,1].
   Robot i walks back and forth over [a_i,b_i] at unit speed; at time t its
   position is a_i + tri((t+th_i) mod 2l_i), l_i = b_i - a_i.
   Idle at point p = sup_t (time until f+1 distinct robots have visited p after t).
   The sup is attained right after a visit, so we scan the visits in [0,H].
   Build: cc -O2 -shared -fPIC -o libidle.so idle.c */
#include <math.h>
#include <stdlib.h>

static double nextafter_prog(double off, double per, double tau) {
  /* smallest off + j*per strictly greater than tau */
  double j = floor((tau - off) / per) + 1.0;
  double v = off + j * per;
  if (v <= tau + 1e-12) v += per;
  return v;
}

/* returns max over grid points of idle; idle_out[q] per point (may be NULL) */
double idle(int k, int f, const double *a, const double *b, const double *th,
            int P, const double *pts, double H, double *idle_out) {
  double worst = 0.0;
  double *nx = malloc(sizeof(double) * k);
  double *o1 = malloc(sizeof(double) * k), *o2 = malloc(sizeof(double) * k), *per = malloc(sizeof(double) * k);
  int *cov = malloc(sizeof(int) * k);
  for (int q = 0; q < P; q++) {
    double p = pts[q];
    int nc = 0;
    for (int i = 0; i < k; i++) {
      double l = b[i] - a[i];
      cov[i] = (p >= a[i] - 1e-12 && p <= b[i] + 1e-12 && l > 1e-9);
      if (!cov[i]) continue;
      nc++;
      per[i] = 2 * l;
      double x = p - a[i];
      if (x < 0) x = 0; if (x > l) x = l;
      o1[i] = fmod(fmod(x - th[i], per[i]) + per[i], per[i]);
      o2[i] = fmod(fmod(2 * l - x - th[i], per[i]) + per[i], per[i]);
    }
    double best = 0.0;
    if (nc < f + 1) { best = INFINITY; }
    else {
      /* scan events: visits of each robot in [0,H] */
      for (int i = 0; i < k; i++) {
        if (!cov[i]) continue;
        for (int s = 0; s < 2; s++) {
          double off = s ? o2[i] : o1[i];
          for (double tau = off; tau <= H; tau += per[i]) {
            /* next visit time of each robot strictly after tau */
            int m = 0;
            for (int j = 0; j < k; j++) {
              if (!cov[j]) continue;
              double v1 = nextafter_prog(o1[j], per[j], tau);
              double v2 = nextafter_prog(o2[j], per[j], tau);
              nx[m++] = (v1 < v2 ? v1 : v2);
            }
            /* (f+1)-th smallest via partial selection */
            for (int r = 0; r <= f; r++) {
              int mi = r;
              for (int u = r + 1; u < m; u++) if (nx[u] < nx[mi]) mi = u;
              double tmp = nx[r]; nx[r] = nx[mi]; nx[mi] = tmp;
            }
            double g = nx[f] - tau;
            if (g > best) best = g;
          }
        }
      }
    }
    if (idle_out) idle_out[q] = best;
    if (best > worst) worst = best;
  }
  free(nx); free(o1); free(o2); free(per); free(cov);
  return worst;
}
