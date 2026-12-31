import numpy as np
pi=np.pi
def speedSq(u):
    s=np.sin(u); c=np.cos(u)
    k=(2*s+pi/2)/(1+s); kp=(2-pi/2)*c/(1+s)**2
    x=-c*k; y=2*s; xp=s*k-c*kp; yp=2*c
    q=x*x+y*y; d=np.sqrt(q); turn=(x*yp-y*xp)/q
    w=pi/2-u
    vx=-2*np.sin(2*u)-x/d-w*turn*y/d
    vy=-2*np.cos(2*u)-y/d+w*turn*x/d
    return vx*vx+vy*vy
u=np.linspace(0,pi/2,2000001)
v=speedSq(u)
print(v.max(), u[v.argmax()], v.min(), u[v.argmin()])
print(v[:5], v[-5:])
for uu in [0,1e-3,1e-2,0.1,0.3,0.5,0.8,1,1.2,1.4,1.5,1.55,1.57,pi/2-1e-3,pi/2]:
    print(uu, 1-speedSq(uu))
