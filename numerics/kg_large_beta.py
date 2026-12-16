"""Check of Proposition 5.21 (C19): for beta >= max(130, 1250/k^2) the boundary-damped Klein-Gordon
characteristic function H(s) = cos(nu) + i k sigma sin(nu)/nu, s = i sigma, sigma^2 = nu^2 + 8 beta,
has a zero nu = pi + t1 with |t1 - i pi eps| <= 5 eps^2, eps = 1/(k sqrt(pi^2+8beta)), and
-Re s1 <= (pi^2 + 16 eps)/(k (pi^2 + 8 beta)).  Also prints r_KG (slowest zero, Newton from many starts)
and 1/r_KG, a lower bound for the constant K of Theorem 5.16 along lambda = 1 - beta h^2.
Exploratory numerics only; not used in any proof.  Usage: python3 kg_large_beta.py"""
import numpy as np

def H(s, beta, k):
    ka = np.sqrt(s * s + 8 * beta + 0j)
    return np.cosh(ka) + k * s * (np.sinh(ka) / ka if abs(ka) > 1e-12 else 1.0)

def newton(f, x, it=200):
    for _ in range(it):
        d = 1e-7 * max(1.0, abs(x))
        x = x - f(x) / ((f(x + d) - f(x - d)) / (2 * d))
    return x

def r_kg(beta, k):
    best = None
    for j in range(60):
        for r0 in [1e-4, 1e-3, 0.01, 0.1, 0.5, 1.0, 2.0]:
            s = newton(lambda s: H(s, beta, k), -r0 + 1j * np.sqrt((j + 0.5) ** 2 * np.pi ** 2 + 8 * beta))
            if abs(H(s, beta, k)) < 1e-8 * max(1, abs(np.cosh(np.sqrt(s*s+8*beta+0j)))) and abs(s) < 1e4:
                best = -s.real if best is None else min(best, -s.real)
    return best

print("   k     beta     eps        |t1-i*pi*eps|/eps^2   -Re s1        bound(C19)    r_KG          1/r_KG      beta*r_KG*8k/pi^2")
for k in [0.5, 1.0, 2.0, 5.0]:
    for beta in [1.0, 10.0, 100.0, 1000.0, 10000.0]:
        s0 = np.sqrt(np.pi ** 2 + 8 * beta); eps = 1 / (k * s0)
        sig = lambda nu: np.sqrt(nu * nu + 8 * beta + 0j)
        phi = lambda t: np.sin(np.pi + t) - 1j * (np.pi + t) * np.cos(np.pi + t) / (k * sig(np.pi + t))
        t1 = newton(phi, 1j * np.pi * eps)
        s1 = 1j * sig(np.pi + t1)
        assert abs(H(s1, beta, k)) < 1e-6
        bound = (np.pi ** 2 + 16 * eps) / (k * s0 ** 2)
        rk = r_kg(beta, k)
        ok = beta >= max(130, 1250 / k ** 2)
        print(f"{k:5.1f} {beta:8.0f}  {eps:.3e}   {abs(t1 - 1j*np.pi*eps)/eps**2:8.4f}{' (hyp)' if ok else '      '}   "
              f"{-s1.real:.6e}  {bound:.6e}  {rk:.6e}  {1/rk:10.3f}  {beta*rk*8*k/np.pi**2:.5f}")
