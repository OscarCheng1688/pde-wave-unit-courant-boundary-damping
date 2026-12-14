"""Exploratory numerical evidence (not proof) for condition (ii) of Corollary 5.15:
Delta t * max_{|w|=1} ||(w - A_h)^{-1}|| in the energy norm of Lemma 5.11(a), along lambda = 1 - beta h^2.
The maximum is sampled at the arguments of all eigenvalues of A_h and at 1500 equispaced points,
then refined by a bounded scalar maximisation (scipy) around the best sample; the result is still a lower bound for the true maximum.
Reuses step_matrix and gram from n3_norm_check.py (same directory)."""
import os
import numpy as np
from scipy.optimize import minimize_scalar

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
        res = lambda a: -1/np.linalg.svd(np.exp(1j*a)*I - B, compute_uv=False)[-1]
        opt = minimize_scalar(res, bounds=(ab - 0.02, ab + 0.02), method='bounded', options={'xatol': 1e-10})
        if -opt.fun > best:
            best, ab = -opt.fun, opt.x
        print(f"  N={N:4d} {dt*best:.4f} {ab:+.5f}")
