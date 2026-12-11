# CLAIMS

Notation: grid $j=0,\dots,M+1$, $N=M+1$, $\Delta t=h=1/N$; `u n j` $=u^n_j$. `IsSolution M ρ₀ ρ₁ u` = interior leapfrog rule at $1\le j\le M$ for all $n$, left rule $u^{n+2}_0=(1+\rho_0)u^{n+1}_1-\rho_0u^n_0$, right rule $u^{n+2}_{M+1}=(1+\rho_1)u^{n+1}_M-\rho_1u^n_{M+1}$. $a^n_j=u^{n+1}_{j+1}-u^n_j$, $b^n_j=u^{n+1}_j-u^n_{j+1}$, $E^n=\sum_{j=0}^{M}\frac12((a^n_j)^2+(b^n_j)^2)$ (Lean `energy`; the paper's physical energy is $E^n/h$).

| ID | Paper | Statement | Lean declaration(s) | Status | Notes |
|---|---|---|---|---|---|
| C0 | Lemma 2.1, Example 6.1 | For all data $u^0,u^1$ the scheme has a solution; an explicit solution with $\rho_0=-1,\rho_1=0,N=2$, $E^0=1$ | `exists_solution`, `ex_isSolution`, `ex_energy_zero` | formalized | satisfiability of hypotheses |
| C1 | Lemma 3.1 | $a^{n+1}_j=a^n_{j+1}$ ($j<M$), $b^{n+1}_{j+1}=b^n_j$ ($j<M$), $a^{n+1}_M=\rho_1b^n_M$, $b^{n+1}_0=\rho_0a^n_0$; ghost-point closure gives $\rho(1+k)=1-k$; $a^2+b^2$ equals the midpoint energy density | `a_shift`, `b_shift`, `a_right`, `b_left`, `ghost_closure`, `density_eq` | formalized | |
| C2 | Theorem 3.2 | $E^{n+1}=E^n-\frac{1-\rho_1^2}2(b^n_M)^2-\frac{1-\rho_0^2}2(a^n_0)^2$; hence $E^{n+1}\le E^n$ if $|\rho_0|,|\rho_1|\le1$ | `energy_succ`, `energy_succ_le` | formalized | |
| C3 | Theorem 3.3 | $a^{n+2N}_j=\rho_0\rho_1a^n_j$, $b^{n+2N}_j=\rho_0\rho_1b^n_j$, $E^{n+2N}=(\rho_0\rho_1)^2E^n$ for all $n$ | `a_period`, `b_period`, `energy_period` | formalized | no sign condition on $\rho$ needed |
| C4 | Corollary 3.4 | $|\rho_i|\le1$ ⇒ $E^n\le((\rho_0\rho_1)^2)^{\lfloor n/2N\rfloor}E^0$; equality at $n=2Nq$ | `energy_decay`, `energy_decay_sharp` | formalized | uniformity in $h$: see paper (time $t=n/N$) |
| C5 | Theorem 3.5 | $\rho_0\rho_1=0$ ⇒ $E^n=0$ for $n\ge2N$; with $\rho_0=-1$, $u^0_0=u^1_0=0$: $E^n=0$ ⇒ $u^n=u^{n+1}=0$; with $\rho_0=-1,\rho_1=0$: $u^n_j=0$ for all $n\ge 2N$, $0\le j\le N$; sharpness for $N=2$ | `energy_extinct`, `state_zero_of_energy_zero`, `extinction`, `ex_not_extinct_before` | formalized | |
| C6 | Proposition 3.6 (continuous law) | $C^2$ solutions of the continuous problem satisfy $\mathcal E(t+2)=(\rho_0\rho_1)^2\mathcal E(t)$ | – | paper-only | classical; short proof via Riemann invariants |
| C7 | Lemma 5.1 | for $\lambda,k\in\mathbb R$, $z,\theta\in\mathbb C$ with $z^2+1=(2-2\lambda^2(1-\cos\theta))z$ and $2\lambda z\sin\theta\cos(N\theta)+k(z^2-1)\sin(N\theta)=0$, $u^n_j=z^n\sin(j\theta)$ solves the scheme at Courant number $\lambda$ (Dirichlet at 0, centred ghost-point damping at $N$) | `sepSol_isSolution` (`IsSolutionL`), example `sepSol_example` | formalized | complex-valued; real/imaginary parts are real solutions (paper) |
| C8 | Theorem 5.2 | $\lambda\in(0,1)$, $k>0$: for $N\ge N_0$ the one-step map has an eigenvalue of modulus $e^{-r_h\Delta t}$, $r_h=\pi^2h^2/(4k(1-\lambda^2))+O(h^3)$; hence $\|A_h^n\|\ge e^{-r_ht_n}$ in every norm and no $h$-uniform exponential decay | – | paper-only | holomorphic implicit function theorem; Lean covers only the algebraic step C7 |
| N1 | Sections 6 and 8 | numerical decay rates for $\lambda<1$; conjecture that the mode of C8 is the slowest | – | numerical evidence / conjecture | not a theorem |

Last passing build for the Lean declarations: https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/48819712380 (commit 10d9af1; later commits change only documentation, paper and numerics unless stated in the README).
