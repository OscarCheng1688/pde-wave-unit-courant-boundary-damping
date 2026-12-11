"""Crossover lam = 1 - beta h^2 (k = 0.5): compare the decay rate of the leapfrog scheme with the
decay rate of the boundary-damped Klein-Gordon equation  v_tt = v_xx - m^2 v,  m^2 = 8 beta,
v(0) = 0,  v_x(1) = -k v_t(1).  Exploratory numerics only (evidence for Conjecture N3, not a proof).

KG eigenvalues s solve  kappa cosh(kappa) + k s sinh(kappa) = 0,  kappa^2 = s^2 + m^2
(even in kappa, so the branch of the square root is irrelevant); roots found by Newton's method
from starting points -r0 + i sqrt((j+1/2)^2 pi^2 + m^2), j < 40.  KG rate = -max Re s.
Usage: python3 kg_crossover.py <dir containing decay_rates.py>
"""
import sys, numpy as np
sys.path.insert(0, sys.argv[1]); from decay_rates import step_matrix

def f(s, m, k):
    ka = np.sqrt(s * s + m * m + 0j)
    return ka * np.cosh(ka) + k * s * np.sinh(ka)

def kg_rate(m, k):
    best = None
    for j in range(40):
        for r0 in [0.01, 0.1, 0.5, 1.0]:
            s = -r0 + 1j * np.sqrt((j + 0.5) ** 2 * np.pi ** 2 + m * m)
            for _ in range(80):
                d = 1e-7
                s = s - f(s, m, k) / ((f(s + d, m, k) - f(s - d, m, k)) / (2 * d))
            if abs(f(s, m, k)) < 1e-9 and abs(s) < 1e4:
                best = -s.real if best is None else min(best, -s.real)
    return best

k = 0.5
print("continuous wave rate (1/2)log|(1+k)/(1-k)| =", f"{0.5*np.log(abs((1+k)/(1-k))):.6f}")
print(" beta    N=20      N=40      N=80      N=160     Richardson  KG rate   KG rate(1/k)  pi^2/(8k beta)")
for beta in [0.03, 0.3, 1.0, 3.0, 10.0, 30.0, 100.0]:
    rs = []
    for N in [20, 40, 80, 160]:
        h = 1 / N; lam = 1 - beta * h * h
        A, dt = step_matrix(N, lam, k)
        rs.append(-np.log(max(abs(np.linalg.eigvals(A)))) / dt)
    rich = (4 * rs[-1] - rs[-2]) / 3          # assumes an O(h^2) error
    print(f"{beta:6.2f} " + " ".join(f"{r:.6f}" for r in rs)
          + f"  {rich:.6f}    {kg_rate(np.sqrt(8*beta), k):.6f}  {kg_rate(np.sqrt(8*beta), 1/k):.6f}      {np.pi**2/(8*k*beta):.6f}")
