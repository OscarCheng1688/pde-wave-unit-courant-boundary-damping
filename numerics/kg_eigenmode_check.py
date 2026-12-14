"""Theorem 5.10 check (k=0.5): Newton root s_N of the discrete characteristic function H_h, started at the
slowest Klein-Gordon eigenvalue s*, gives -exp(s_N dt) = slowest eigenvalue of A_h. Exploratory numerics only.
Usage: python3 kg_eigenmode_check.py <dir containing decay_rates.py>"""
import numpy as np, sys
sys.path.insert(0, sys.argv[1])
from decay_rates import step_matrix
def q(z): return np.arccos(z+0j)**2
def H_h(s,h,beta,k):
    lam=1-beta*h*h; z=np.cosh(s*lam*h/2)/lam; xi2=4*q(z)/h**2; xi=np.sqrt(xi2)
    S=lambda x: np.sin(x)/x
    return np.cos(xi)*S(h*xi)+(k/lam)*np.sinh(s*lam*h)/h*S(xi)
def H(s,beta,k):
    ka=np.sqrt(s*s+8*beta+0j); return np.cosh(ka)+k*s*np.sinh(ka)/ka
k=0.5
for beta in [1.0,10.0]:
    # KG slowest root
    best=None
    for j in range(10):
        s=-0.3+1j*np.sqrt((j+.5)**2*np.pi**2+8*beta)
        for _ in range(60):
            d=1e-7; s-=H(s,beta,k)/((H(s+d,beta,k)-H(s-d,beta,k))/(2*d))
        if abs(H(s,beta,k))<1e-10 and (best is None or s.real>best.real): best=s
    for N in [20,80]:
        h=1/N; s=best
        for _ in range(60):
            d=1e-7; s-=H_h(s,h,beta,k)/((H_h(s+d,h,beta,k)-H_h(s-d,h,beta,k))/(2*d))
        lam=1-beta*h*h; zz=-np.exp(s*lam*h)
        A,dt=step_matrix(N,lam,k); ev=np.linalg.eigvals(A)
        print(f"beta={beta} N={N} s*={best:.6f} s_h={s:.6f} |H_h|={abs(H_h(s,h,beta,k)):.1e} dist(-w,spec)={np.min(abs(ev-zz)):.1e} -Re s_h={-s.real:.6f} r_h={-np.log(max(abs(ev)))/dt:.6f}")
