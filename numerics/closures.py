"""Spectral radius of the Courant-number-one scheme (Dirichlet at 0, gain k at N) for three
boundary closures: centred ghost point, backward one-sided, centred-in-time one-sided.
Exploratory numerics only."""
import numpy as np
def mat(N,k,closure):
    # unknowns u_1..u_N, u_0=0; state (u^{n-1},u^n) -> (u^n,u^{n+1}); lam=1
    L=np.zeros((N,N)); P=np.zeros((N,N))
    for i in range(N-1):
        if i>0: L[i,i-1]=1
        L[i,i+1]=1; P[i,i]=-1
    if closure=='ghost':      # (1+k)u_N^{n+1} = 2u_{N-1}^n - (1-k)u_N^{n-1}
        L[N-1,N-2]=2/(1+k); P[N-1,N-1]=-(1-k)/(1+k)
    elif closure=='centred_onesided':  # u_N^{n+1}=u_N^{n-1}-(2/k)(u_N^n-u_{N-1}^n)
        L[N-1,N-1]=-2/k; L[N-1,N-2]=2/k; P[N-1,N-1]=1
    A=np.block([[np.zeros((N,N)),np.eye(N)],[P,L]])
    if closure=='backward':   # (1+k)u_N^{n+1} = u_{N-1}^{n+1} + k u_N^n  (implicit in u_{N-1}^{n+1}, which is known from interior)
        # u_{N-1}^{n+1} = u_N^n + u_{N-2}^n - u_{N-1}^{n-1}
        row=np.zeros(2*N)
        row[N+N-1]+=1/(1+k); row[N+N-3 if N>=2 else 0]+= (1/(1+k)) if N>=2 else 0
        row[N-2]+=-1/(1+k); row[N+N-1]+=k/(1+k)
        A[2*N-1,:]=row
    return A
for closure in ['ghost','backward','centred_onesided']:
    print(closure)
    for N in [10,20,40,80,160]:
        A=mat(N,0.5,closure); ev=np.linalg.eigvals(A); r=max(abs(ev))
        print(f"  N={N:4d} spectral radius {r:.8f}  rate*(1/dt) {-np.log(r)*N:.6f}")
