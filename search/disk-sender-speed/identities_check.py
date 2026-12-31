import numpy as np
pi=np.pi; p=pi/2
for u in [0.3,1.0]:
    s=np.sin(u); c=np.cos(u)
    k=(2*s+p)/(1+s); kp=(2-p)*c/(1+s)**2
    x=-c*k; y=2*s; xp=s*k-c*kp; yp=2*c
    q=x*x+y*y; d=np.sqrt(q); h=x*yp-y*xp; w=p-u
    nx=-2*np.sin(2*u)*d*q-x*q-w*h*y; ny=-2*np.cos(2*u)*d*q-y*q+w*h*x
    sig=1+s; tau0=p+p*s+(2-p)*s*s; b=p+2*s+(4-2*p)*s*s; Q=p*p+(4*p-p*p)*s+(8-4*p)*s*s; a0=2*s*(p-1+(2-p)*s)
    T0=2*tau0/sig; b0=b/sig
    S=np.sin(2*u); C=np.cos(2*u)
    print('q',q-Q/sig,'h',h+T0,'a0',S*x+C*y+a0,'cb0',S*y-C*x-c*b0)
    G=4*q*q+w*w*T0*T0-d*(4*q*a0+4*w*c*T0*b0)
    print(nx*nx+ny*ny-(d*q)**2, q*G)
    G2=4*q*q+w*w*h*h+4*d*q*(S*x+C*y)+4*d*w*h*(S*y-C*x)
    print(q*G2)
