"""Exploratory numerics (not proof) for the strong form of N3: Delta t * max over 800 equispaced points of the
half circle |w| = exp(-omega*Delta t) of ||(w - A_h)^{-1}||_E along lambda = 1 - beta h^2, omega = frac * r_*, k = 0.5.
Sampled values are lower bounds for the maxima. Run from the repository root: python3 numerics/n3_inner_resolvent.py"""
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c16_identities_check import step_matrix, gram
import mpmath as mp
k=0.5
def rKG(beta):
    H=lambda s: mp.cosh(mp.sqrt(s*s+8*beta))+k*s*mp.sinh(mp.sqrt(s*s+8*beta))/mp.sqrt(s*s+8*beta)
    best=None
    for re in np.linspace(-3,0,7):
        for im in np.linspace(0,40,41):
            try: z=mp.findroot(H,mp.mpc(re,im))
            except Exception: continue
            if abs(H(z))<1e-10 and float(mp.re(z))<0:
                r=-float(mp.re(z)); best=r if best is None else min(best,r)
    return best
for beta in [1.0,10.0]:
    rs=min(rKG(beta), 0.5*np.log(3)); print("beta",beta,"r*",rs, flush=True)
    for frac in [0.5,0.9]:
        om=frac*rs; row=[]
        for N in [20,40,80]:
            h=1/N; lam=1-beta*h*h; dt=lam*h; A=step_matrix(N,lam,k); G=gram(N,lam)
            Lc=np.linalg.cholesky(G).T; B=Lc@A@np.linalg.inv(Lc); rad=np.exp(-om*dt)
            best=0
            for t in np.linspace(0,np.pi,800):
                sv=np.linalg.svd(rad*np.exp(1j*t)*np.eye(2*N)-B,compute_uv=False)[-1]; best=max(best,1/sv)
            row.append(round(dt*best,3))
        print("  omega=%.2f r*:"%frac, row, flush=True)
