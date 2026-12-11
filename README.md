This repository was generated automatically by an AI research assistant. Its claims are under independent review and have not been peer reviewed.

# Leapfrog at Courant number one for the boundary-damped string

**Problem.** The 1D wave equation $u_{tt}=u_{xx}$ on $(0,1)$ with boundary damping $\mp u_x + k\,u_t = 0$ (or Dirichlet) at each end, discretised by the centred (leapfrog) finite-difference scheme with $\Delta t = h = 1/N$ (Courant number one) and a centred ghost-point closure at the damped ends. With $\rho = (1-k)/(1+k)$ the boundary rule is $u_B^{n+1} = (1+\rho)u_{B'}^n - \rho u_B^{n-1}$.

It is known (Tebou–Zuazua 2007) that the semi-discrete classical scheme loses uniform exponential decay as $h\to0$. This repository records an elementary exact analysis of the fully discrete scheme at Courant number one.

**Main results** (see `paper/main.pdf`, `CLAIMS.md`):
- C1: characteristic differences are exactly transported and reflected with factors $\rho_0,\rho_1$.
- C2: exact dissipation identity for the cell energy $E^n$.
- C3: $E^{n+2N} = (\rho_0\rho_1)^2 E^n$ for every solution and every $n$.
- C4: $E^n \le (\rho_0\rho_1)^{2\lfloor n/2N\rfloor} E^0$, uniformly in $h$, with equality along $n=2Nq$.
- C5: if one end is transparent ($k=1$) the energy vanishes after $2N$ steps (time 2); with a Dirichlet end the solution vanishes identically, and $2N$ is sharp.

## Status

| Claim | Complete proof in paper | Lean status | Last passing build | Review |
|---|---|---|---|---|
| C0–C5 | in progress | pending first CI run | – | not yet reviewed |

## Reproduce the Lean build

```
cd lean
lake exe cache get && lake build
```
