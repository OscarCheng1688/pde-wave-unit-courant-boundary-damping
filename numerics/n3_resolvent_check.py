"""Exploratory numerical evidence (not proof) for condition (ii) of Corollary 5.15:
Delta t * max_{|w|=1} ||(w - A_h)^{-1}|| in the energy norm of Lemma 5.11(a), along lambda = 1 - beta h^2.
The maximum is sampled at the arguments of all eigenvalues of A_h and at 1500 equispaced points.
Reuses step_matrix and gram from n3_norm_check.py (same directory)."""
import os
import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "n3_norm_check.py")).read().split("def main():")[0]
ns = {}
exec(src, ns)
step_matrix, gram = ns['step_matrix'], ns['gram']

k = 0.5
print(f"k={k}; columns: N, Delta t * max ||(w-A_h)^-1||_E, argument of maximiser")
for beta in [1.0, 10.0]:
    print("beta", beta)
    for N in [20, 40, 80, 160]:
        h = 1/N; lam = 1 - beta*h*h; dt = lam*h
        A = step_matrix(N, lam, k)
        L = np.linalg.cholesky(gram(N, lam)); B = L.T @ A @ np.linalg.inv(L.T)
        ev = np.linalg.eigvals(B)
        angs = np.concatenate([np.angle(ev), np.linspace(-np.pi, np.pi, 1500)])
        I = np.eye(2*N); best = 0; ab = 0
        for a in angs:
            smin = np.linalg.svd(np.exp(1j*a)*I - B, compute_uv=False)[-1]
            if 1/smin > best:
                best, ab = 1/smin, a
        print(f"  N={N:4d} {dt*best:.4f} {ab:+.4f}")
