# Exploratory check of Theorem 5.6 (C12): Newton root of G vs. eigenvalues of the one-step map A_h.
# Numerical evidence only; k = 0.5, Dirichlet at x=0, centred ghost-point damping at x=1.
import numpy as np
def step_matrix(N,lam,k):
    A=np.zeros((2*N,2*N))
    for i in range(N): A[i,N+i]=1
    w=lambda j: N+j-1; v=lambda j: j-1
    for j in range(1,N):
        r=N+j-1; A[r,w(j)]+=2-2*lam**2; A[r,v(j)]-=1
        A[r,w(j+1)]+=lam**2
        if j>=2: A[r,w(j-1)]+=lam**2
    r=2*N-1; A[r,w(N)]+=2*(1-lam**2)/(1+lam*k)
    if N>1: A[r,w(N-1)]+=2*lam**2/(1+lam*k)
    A[r,v(N)]-=(1-lam*k)/(1+lam*k); return A
def G(eta,sig,tau,k):
    lam=np.sqrt(1-sig**2); d=sig*tau*(np.pi+eta)
    gx=lambda x: np.sin(x)/x if x!=0 else 1.0
    R=np.sqrt(1+lam**2*tau**2*(np.pi+eta)**2*gx(d/2)**2/4)
    return lam*tau*(np.pi+eta)*gx(d)*np.cos(eta)+2j*k*R*np.sqrt(1-sig**2*R**2)*np.sin(eta)
def solve(sig,tau,k):
    eta=1j*np.pi*tau/(2*k)
    for _ in range(60):
        f=G(eta,sig,tau,k); dh=1e-7
        df=(G(eta+dh,sig,tau,k)-G(eta-dh,sig,tau,k))/(2*dh)
        eta=eta-f/df
    return eta, abs(G(eta,sig,tau,k))
k=0.5
print(" N    lam        sig     tau    r_eig       r_newton    lead        (r-lead)/(h/sig)^3")
for N in [40,80,160,320]:
    h=1/N
    for lam in [1-h, 1-np.sqrt(h)/4, 0.99, 0.9]:
        sig=np.sqrt(1-lam**2); tau=h/sig
        eta,res=solve(sig,tau,k)
        d=h*(np.pi+eta); S=np.sqrt(sig**2+lam**2*np.sin(d/2)**2)
        psi=2*np.arcsin(S); r_new=psi.imag/(lam*h)
        ev=np.linalg.eigvals(step_matrix(N,lam,k)); rmax=np.max(np.abs(ev))
        r_eig=-np.log(rmax)/(lam*h)
        # also check the Newton mode is an eigenvalue
        zN=-np.exp(1j*psi); dist=np.min(np.abs(ev-zN))
        lead=np.pi**2*h**2/(4*k*sig**2)
        print(f"{N:4d} {lam:.6f} {sig:.4f} {tau:.4f} {r_eig:.6e} {r_new:.6e} {lead:.6e} {(r_new-lead)/tau**3:+.3f}  res={res:.1e} dist={dist:.1e}")
