"""Theorem 5.11 check: along lambda = 1 - beta h^2 the spectral decay rate r_h = -log(spectral radius)/dt
should tend to min(r_wave, r_KG(beta,k)), r_wave = (1/2) log|(1+k)/(1-k)| (= +inf for k = 1).
Also prints the smallest rate among eigenvalues with Re z > 0 (smooth/wave branch) and Re z < 0
(sawtooth/Klein-Gordon branch). Exploratory numerics only (dense eigenvalues, N <= 160).
Usage: python3 kg_limit_check.py <dir containing decay_rates.py>"""
import sys, numpy as np
sys.path.insert(0, sys.argv[1]); from decay_rates import step_matrix

def kg_rate(beta, k):
    m2 = 8 * beta
    def f(s):
        ka = np.sqrt(s * s + m2 + 0j)
        return np.cosh(ka) + k * s * np.sinh(ka) / ka
    best = None
    for j in range(40):
        for r0 in [0.01, 0.1, 0.5, 1.0, 2.0]:
            s = -r0 + 1j * np.sqrt((j + 0.5) ** 2 * np.pi ** 2 + m2)
            for _ in range(100):
                d = 1e-7
                s = s - f(s) / ((f(s + d) - f(s - d)) / (2 * d))
            if abs(f(s)) < 1e-9 and abs(s) < 1e4:
                best = -s.real if best is None else min(best, -s.real)
    return best

print(" k     beta   N=20      N=40      N=80      N=160    | wave-br(160) saw-br(160) | r_wave    r_KG      min")
for k in [0.2, 0.5, 1.0, 2.0, 5.0]:
    rw = np.inf if k == 1 else 0.5 * np.log(abs((1 + k) / (1 - k)))
    for beta in [0.1, 1.0, 10.0]:
        rs = []
        for N in [20, 40, 80, 160]:
            h = 1 / N; lam = 1 - beta * h * h
            A, dt = step_matrix(N, lam, k)
            ev = np.linalg.eigvals(A)
            rs.append(-np.log(max(abs(ev))) / dt)
        rate = -np.log(np.abs(ev)) / dt
        wb = rate[ev.real > 0].min(); sb = rate[ev.real < 0].min()
        rk = kg_rate(beta, k)
        print(f"{k:4.1f} {beta:6.1f}  " + " ".join(f"{r:.6f}" for r in rs)
              + f" | {wb:.6f}    {sb:.6f}  | {rw:.6f}  {rk:.6f}  {min(rw, rk):.6f}")
