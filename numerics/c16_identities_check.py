"""Rounding-level checks of the algebraic identities used in the proof of Theorem 5.16 (C16):
data split (5.x Esplit), reduced equations, energy identity, discrete Rellich identity, flipped problem,
correctors, boundary dissipation. Plus a sample of Delta t * ||(w - A_h)^{-1}||_E for lambda in [1-beta h^2, 1)
(sampled on a grid of the unit circle: a lower bound for the maximum; exploratory, not proof)."""
import numpy as np

def step_matrix(N, lam, k):
    A = np.zeros((2*N, 2*N)); A[:N, N:] = np.eye(N)
    for j in range(1, N):
        r = N + j - 1
        A[r, j-1] = -1.0; A[r, N+j-1] += 2 - 2*lam**2; A[r, N+j] += lam**2
        if j >= 2: A[r, N+j-2] += lam**2
    r = 2*N - 1
    A[r, N-1] = -(1 - lam*k)/(1 + lam*k); A[r, 2*N-1] = 2*(1 - lam**2)/(1 + lam*k)
    if N >= 2: A[r, 2*N-2] = 2*lam**2/(1 + lam*k)
    return A

def gram(N, lam):   # ||(p,q)||_E^2 = ||q-p||^2 + lam^2 a(p,q)
    W = np.eye(N); W[-1, -1] = 0.5
    D = np.eye(N) - np.eye(N, k=-1); K = D.T @ D
    C = -W + lam**2*K/2
    return np.block([[W, C], [C, W]])

rng = np.random.default_rng(5)
cr = lambda n: rng.standard_normal(n) + 1j*rng.standard_normal(n)
ext = lambda v: np.concatenate([[0], v])
a = lambda X: np.sum(abs(np.diff(ext(X)))**2)
wn2 = lambda X: np.sum(abs(X[:-1])**2) + 0.5*abs(X[-1])**2
flip = lambda X: X*(-1.0)**np.arange(1, len(X)+1)
En = lambda G, x: np.real(np.conj(x) @ G @ x)

def identities():
    worst = 0.0
    for (N, beta, k, alpha) in [(9, 1.0, 0.5, 0.4), (16, 10.0, 2.0, 2.9), (31, 3.0, 1.0, -1.2), (40, 0.5, 0.3, 3.1)]:
        h = 1/N; lam = 1 - beta*h*h; A = step_matrix(N, lam, k); G = gram(N, lam)
        w = np.exp(1j*alpha); c = 1 - (1 - np.cos(alpha))/lam**2
        f, g = cr(N), cr(N); y = np.concatenate([f, g])
        x = np.linalg.solve(w*np.eye(2*N) - A, y); p, q = x[:N], x[N:]
        s, d = f + g, g - f; sc = 1 + np.max(abs(x))**2
        e = {}
        QL = lambda v: wn2(v) - lam**2/4*a(v)
        e['elem'] = abs(a(q) + a(flip(q)) - 4*wn2(q))
        e['Esplit'] = abs(En(G, y) - (QL(d) + lam**2/4*a(s))) + abs(QL(d) - ((1-lam**2)*wn2(d) + lam**2/4*a(flip(d))))
        e['p'] = np.max(abs(p - np.conj(w)*(q + f)))
        qe = ext(q); F = -(g - np.conj(w)*f)/lam**2
        e['redint'] = np.max(abs(np.array([qe[j+1]+qe[j-1]-2*c*qe[j] for j in range(1, N)]) - F[:N-1]))
        Gb = (1 + lam*k)*g[-1] - (1 - lam*k)*np.conj(w)*f[-1]
        e['redbd'] = abs(2*lam**2*(c*q[-1] - q[-2]) + 2j*lam*k*np.sin(alpha)*q[-1] - Gb)
        S = np.sum(F[:N-1]*np.conj(q[:N-1])); mN = abs(q[-1])**2; GQ = Gb*np.conj(q[-1])
        e['energyid'] = (abs(S.real - (-a(q) + 2*(1-c)*wn2(q) + GQ.real/(2*lam**2)))
                         + abs(S.imag - (-(k/lam)*np.sin(alpha)*mN + GQ.imag/(2*lam**2))))/sc
        R = sum(j*F[j-1]*np.conj(qe[j+1] - qe[j-1]) for j in range(1, N)).real
        dl = q[-1] - q[-2]
        e['delta'] = abs(dl - ((1-c)*q[-1] - 1j*(k/lam)*np.sin(alpha)*q[-1] + Gb/(2*lam**2)))
        e['rellich'] = abs((1+c)*a(q) - (N*abs(dl)**2 + 2*N*c*(1-c)*mN + (1 - 2*N*(1-c))*GQ.real/(2*lam**2) - R - S.real))/sc
        e['1-w'] = np.max(abs((1-w)*q - (-w*(q-p) - f))) + np.max(abs((1+w)*q - (w*(q+p) - f)))
        se, ee = ext(s), ext(q - p); sp = lambda j: se[j] if 0 <= j <= N else 0
        lhs = sum(j*se[j]*np.conj(ee[j+1]-ee[j-1]) for j in range(1, N))
        rhs = sum(((j-1)*sp(j-1) - (j+1)*sp(j+1))*np.conj(ee[j]) for j in range(1, N)) + N*se[N]*np.conj(ee[N-1]) + (N-1)*se[N-1]*np.conj(ee[N])
        e['sbp'] = abs(lhs - rhs)/sc
        Q = flip(q); Qe = ext(Q); cp = -c
        e['flip'] = (np.max(abs(np.array([Qe[j+1]+Qe[j-1]-2*cp*Qe[j] for j in range(1, N)]) + flip(F)[:N-1]))
                     + abs(2*lam**2*(cp*Q[-1] - Q[-2]) + 2j*lam*k*(-np.sin(alpha))*Q[-1] + (-1)**N*Gb))
        mu = 2*(1-lam**2)/lam**2
        e['cprime'] = abs(cp - (1 - (1 + np.cos(alpha))/lam**2 + mu)) + abs(abs(1+w)**2 - (2*lam**2*(1-cp) + 4*(1-lam**2)))
        kap = (1+np.conj(w))/(4*lam**2*(1+c)); Fd = -(1+np.conj(w))*d/(2*lam**2); qt = ext(kap*d); de = ext(d)
        e['corrD'] = np.max(abs(np.array([qt[j+1]+qt[j-1]-2*c*qt[j] - Fd[j-1] - kap*(de[j+1]+2*de[j]+de[j-1]) for j in range(1, N)])))
        kp = (1-np.conj(w))/(4*lam**2*(1-c)); Fs = -(1-np.conj(w))*s/(2*lam**2); qt = ext(-kp*s)
        e['corrS'] = np.max(abs(np.array([qt[j+1]+qt[j-1]-2*c*qt[j] - Fs[j-1] + kp*(se[j+1]-2*se[j]+se[j-1]) for j in range(1, N)])))
        Ax = A @ x; Dn = lam*k/2*abs(Ax[-1] - p[-1])**2
        e['dissip'] = (abs(Dn - (2*(np.conj(y) @ G @ (w*x)).real - En(G, y)))
                       + abs((Ax[-1]-p[-1]) - (2j*np.sin(alpha)*q[-1] - (g[-1] + np.conj(w)*f[-1]))))/sc
        worst = max(worst, max(e.values()))
        print(f"N={N} beta={beta} k={k} alpha={alpha}: max error {max(e.values()):.1e}")
    print(f"worst (relative where large) error: {worst:.1e}")

def resolvent_sample(k=0.5, M=2000):
    print(f"k={k}: Delta t * max over {M} points of |w|=1 of ||(w-A_h)^{{-1}}||_E (lower bound for the max)")
    for beta in [1.0, 10.0]:
        for theta in [0.5, 1.0]:
            row = []
            for N in [20, 40, 80]:
                h = 1/N; lam = 1 - theta*beta*h*h; dt = lam*h
                A = step_matrix(N, lam, k); G = gram(N, lam)
                Lc = np.linalg.cholesky(G).T            # ||x||_E = |Lc x|
                B = Lc @ A @ np.linalg.inv(Lc)
                best = 0.0
                for t in np.linspace(0, np.pi, M):      # A real: spectrum symmetric
                    sv = np.linalg.svd(np.exp(1j*t)*np.eye(2*N) - B, compute_uv=False)[-1]
                    best = max(best, 1/sv)
                row.append(f"N={N}: {dt*best:.3f}")
            print(f"  beta={beta}, lambda=1-{theta}*beta*h^2: " + ", ".join(row))

if __name__ == "__main__":
    identities()
    resolvent_sample()
