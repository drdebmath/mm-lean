"""Numerical check of speedSq u <= 1 on [0, pi/2] for the Lean definitions of
MobilityMatters/Survey/EvacuationRows/DiskSenderReceiver.lean (namespace DiskSenderSpeed).
Uses mpmath with 40 digits.  Also cross-checks velX, velY against a numerical derivative
of the paper's formulas (3), (4)."""
from mpmath import mp, mpf, sin, cos, sqrt, pi, diff, linspace
mp.dps = 40

def k(u): return (2*sin(u) + pi/2)/(1 + sin(u))
def kP(u): return (2 - pi/2)*cos(u)/(1 + sin(u))**2
def x(u): return -cos(u)*k(u)
def y(u): return 2*sin(u)
def xP(u): return sin(u)*k(u) - cos(u)*kP(u)
def yP(u): return 2*cos(u)
def d(u): return sqrt(x(u)**2 + y(u)**2)
def turn(u): return (x(u)*yP(u) - y(u)*xP(u))/(x(u)**2 + y(u)**2)
def velX(u): return -2*sin(2*u) - x(u)/d(u) - (pi/2 - u)*turn(u)*y(u)/d(u)
def velY(u): return -2*cos(2*u) - y(u)/d(u) + (pi/2 - u)*turn(u)*x(u)/d(u)
def speedSq(u): return velX(u)**2 + velY(u)**2

# the paper's formulas (3), (4), t = 2u
def alpha(t): return 1 - pi/2 + (-2 + pi/2)*sin(t/2)
def f(t):
    D = sqrt(sin(t)**2 + (alpha(t) - cos(t))**2)
    return cos(t) + (alpha(t) - cos(t))*(pi - t)/2/D
def g(t):
    D = sqrt(sin(t)**2 + (alpha(t) - cos(t))**2)
    return -sin(t) + sin(t)*(pi - t)/2/D

if __name__ == "__main__":
    N = 20000
    worst = (mpf(-1), None)
    for i in range(N + 1):
        u = (pi/2)*i/N
        v = speedSq(u)
        if v > worst[0]: worst = (v, u)
    print("max speedSq on grid of", N, ":", worst[0], "at u =", worst[1])
    # interior max
    best = max((speedSq((pi/2)*i/N), (pi/2)*i/N) for i in range(1, N))
    print("max over interior grid points:", best)
    # cross-check with the paper's formulas
    for u in [mpf('0.05'), mpf('0.3'), mpf('0.8'), mpf('1.2'), mpf('1.5')]:
        fx = diff(lambda z: f(2*z), u); gy = diff(lambda z: g(2*z), u)
        print(u, "paper speed^2 =", fx**2 + gy**2, " Lean speedSq =", speedSq(u))
    for u in [mpf('0'), mpf('0.001'), mpf('0.01'), mpf('0.1'), mpf('0.5'), mpf('1'), mpf('1.4'), mpf('1.55'), mpf('1.57'), pi/2]:
        print(float(u), float(1 - speedSq(u)))
