"""Decay rate of the leapfrog scheme for u_tt = u_xx on (0,1), u(0)=0, u_x(1) = -k u_t(1),
centred ghost-point closure, Courant number lam = dt/h.  Exploratory numerics only.

Rate = -log(spectral radius of the one-step map)/dt  (amplitude decay per unit time);
the energy decays at twice this rate.  Continuous value: (1/2) log|(1+k)/(1-k)|.
"""
import numpy as np, sys

def step_matrix(N, lam, k):
    h = 1.0 / N
    # unknowns u_1..u_N (u_0 = 0 Dirichlet); state (u^{n-1}, u^n) -> (u^n, u^{n+1})
    L = np.zeros((N, N)); P = np.zeros((N, N))   # u^{n+1} = L u^n + P u^{n-1}
    l2 = lam * lam
    for i in range(N - 1):          # grid j = i+1, 1 <= j <= N-1
        L[i, i] = 2 - 2 * l2
        if i > 0: L[i, i - 1] = l2
        L[i, i + 1] = l2
        P[i, i] = -1
    # j = N with ghost u_{N+1} = u_{N-1} - (k/lam)*(u_N^{n+1} - u_N^{n-1})  [centred u_x + k u_t = 0]
    # (1 + lam*k) u_N^{n+1} = (2-2 l2) u_N + 2 l2 u_{N-1} - (1 - lam*k) u_N^{n-1}
    c = l2 * k / lam
    L[N - 1, N - 1] = (2 - 2 * l2) / (1 + c)
    L[N - 1, N - 2] = 2 * l2 / (1 + c)
    P[N - 1, N - 1] = -(1 - c) / (1 + c)
    A = np.block([[np.zeros((N, N)), np.eye(N)], [P, L]])
    return A, lam * h

if __name__ == "__main__":
    k = float(sys.argv[1]) if len(sys.argv) > 1 else 0.5
    print(f"k = {k}, continuous amplitude rate = {0.5*np.log(abs((1+k)/(1-k))):.6f}")
    print("lam      N   rate(spectral abscissa)")
    for lam in [1.0, 0.9, 0.5]:
        for N in [10, 20, 40, 80, 160]:
            A, dt = step_matrix(N, lam, k)
            r = max(abs(np.linalg.eigvals(A)))
            print(f"{lam:4.2f} {N:5d}   {-np.log(r)/dt:.6f}")
