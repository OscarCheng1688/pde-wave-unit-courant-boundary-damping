"""Exploratory numerical evidence (not proof) for a strengthened form of conjecture N3:
along lambda = 1 - beta h^2 the eigenvectors of A_h form a Riesz basis of C^{2N}, uniformly in h, in the energy
norm of Lemma 5.11(a). Prints cond_E(V) = ||V|| ||V^{-1}|| for the matrix V of unit (energy-norm) eigenvectors,
and the minimal distance between the numbers s = log(z)/dt (principal log) over distinct eigenvalues z.
If cond_E(V) <= kappa then ||A_h^n||_E <= kappa rho(A_h)^n = kappa exp(-r_h t_n) for all n.
Usage: python3 riesz_check.py   (run from any directory; imports step_matrix, gram from n3_norm_check.py)"""
import os, sys, numpy as np
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "n3_norm_check.py")).read().split("def main():")[0]
exec(src)

print("   k   beta     N   cond_E(V)   min|s_m - s_n|   r_h")
for k in [0.5, 2.0]:
    for beta in [1.0, 10.0]:
        for N in [20, 40, 80, 160]:
            h = 1 / N; lam = 1 - beta * h * h; dt = lam * h
            A = step_matrix(N, lam, k)
            L = np.linalg.cholesky(gram(N, lam)); B = L.T @ A @ np.linalg.inv(L.T)   # B is A_h in an E-orthonormal basis
            ev, V = np.linalg.eig(B)
            V = V / np.linalg.norm(V, axis=0)
            sv = np.linalg.svd(V, compute_uv=False)
            s = np.log(ev.astype(complex)) / dt
            d = np.abs(s[:, None] - s[None, :]) + np.eye(len(s)) * 1e9
            rh = -np.log(np.max(np.abs(ev))) / dt
            print(f"{k:4.1f} {beta:6.1f} {N:5d}  {sv[0]/sv[-1]:9.4f}   {d.min():10.4f}     {rh:.6f}")
