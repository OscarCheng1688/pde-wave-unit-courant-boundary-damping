"""Exploratory numerical evidence (not proof) for the remaining part of conjecture N3 (uniform norm bound).
Scheme (5.1)-(5.2), lambda = 1 - beta h^2, energy norm of Lemma 5.11(a).
Q(N) = max over sampled t_n <= T (every step for n < 4N, then every N//20 steps) of ||A_h^n||_E * exp(omega t_n), omega = frac * r_*, r_* = min(r_wave, r_KG)."""
import sys
import numpy as np

def step_matrix(N, lam, k):
    A = np.zeros((2*N, 2*N))
    A[:N, N:] = np.eye(N)
    for j in range(1, N):            # row for u_j^{n+1}, j=1..N-1 (index j-1)
        r = N + j - 1
        A[r, j-1] = -1.0              # -u^{n-1}_j
        A[r, N + j - 1] += 2 - 2*lam**2
        A[r, N + j] += lam**2         # u_{j+1}
        if j >= 2:
            A[r, N + j - 2] += lam**2 # u_{j-1}
    r = 2*N - 1
    A[r, N - 1] = -(1 - lam*k)/(1 + lam*k)
    A[r, 2*N - 1] = 2*(1 - lam**2)/(1 + lam*k)
    if N >= 2:
        A[r, 2*N - 2] = 2*lam**2/(1 + lam*k)
    return A

def gram(N, lam):
    W = np.eye(N); W[-1, -1] = 0.5
    D = np.eye(N) - np.eye(N, k=-1)
    K = D.T @ D
    C = -W + lam**2 * K / 2
    return np.block([[W, C], [C, W]])

def rKG(beta, k):
    # slowest zero of H(s)=cosh kappa + k s sinh(kappa)/kappa: Newton (mpmath.findroot) from a grid of starts
    import mpmath as mp
    H = lambda s: mp.cosh(mp.sqrt(s*s+8*beta)) + k*s*mp.sinh(mp.sqrt(s*s+8*beta))/mp.sqrt(s*s+8*beta)
    best = None
    for re in np.linspace(-3, 0, 7):
        for im in np.linspace(0, 40, 41):
            try:
                z = mp.findroot(H, mp.mpc(re, im))
            except Exception:
                continue
            if abs(H(z)) < 1e-10 and float(mp.re(z)) < 0:
                r = -float(mp.re(z))
                best = r if best is None else min(best, r)
    return best

def main():
    k = float(sys.argv[1]) if len(sys.argv) > 1 else 0.5
    T, frac = 30.0, 0.9
    print(f"k={k}, T={T}, omega={frac}*r_*, energy norm of Lemma 5.11(a)")
    for beta in [1.0, 10.0]:
        rk = rKG(beta, k)
        rw = 0.5*np.log(abs((1+k)/(1-k))) if k != 1 else np.inf
        rs = min(rk, rw); om = frac*rs
        print(f"beta={beta}: r_KG={rk:.6f}, r_wave={rw:.6f}, omega={om:.6f}")
        for N in [20, 40, 80, 160]:
            h = 1.0/N; lam = 1 - beta*h*h; dt = lam*h
            A = step_matrix(N, lam, k)
            L = np.linalg.cholesky(gram(N, lam))
            B = L.T @ A @ np.linalg.inv(L.T)
            nmax = int(T/dt); P = np.eye(2*N); Q = 1.0; nQ = 0; n1 = np.linalg.norm(B, 2)
            for n in range(1, nmax+1):
                P = B @ P
                if n % max(1, N//20) == 0 or n < 4*N:
                    val = np.linalg.norm(P, 2)*np.exp(om*n*dt)
                    if val > Q: Q, nQ = val, n
            rh = -np.log(max(abs(np.linalg.eigvals(A))))/dt
            print(f"  N={N:4d} ||A||_E={n1:.6f} r_h={rh:.6f} Q={Q:.4f} at t={nQ*dt:.2f}")
main()
