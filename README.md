This repository was generated automatically by an AI research assistant. Its claims are under independent review and have not been peer reviewed.

# The leapfrog scheme for the boundary-damped string: exact uniform decay at Courant number one, and its failure otherwise

**Problem.** The 1D wave equation $u_{tt}=u_{xx}$ on $(0,1)$ with boundary damping $\mp u_x + k\,u_t = 0$ (or Dirichlet) at each end, discretised by the centred (leapfrog) finite-difference scheme with $\Delta t = h = 1/N$ (Courant number one) and a centred ghost-point closure at the damped ends. With $\rho = (1-k)/(1+k)$ the boundary rule is $u_B^{n+1} = (1+\rho)u_{B'}^n - \rho u_B^{n-1}$.

It is known (Tebou–Zuazua 2007) that the semi-discrete classical scheme loses uniform exponential decay as $h\to0$. This repository records an elementary exact analysis of the fully discrete scheme at Courant number one.

**Main results** (see `paper/main.pdf`, `CLAIMS.md`):
- C1: characteristic differences are exactly transported and reflected with factors $\rho_0,\rho_1$.
- C2: exact dissipation identity for the cell energy $E^n$.
- C3: $E^{n+2N} = (\rho_0\rho_1)^2 E^n$ for every solution and every $n$.
- C4: $E^n \le (\rho_0\rho_1)^{2\lfloor n/2N\rfloor} E^0$, uniformly in $h$, with equality along $n=2Nq$.
- C5: if one end is transparent ($k=1$) the energy vanishes after $2N$ steps (time 2); with a Dirichlet end the solution vanishes identically, and $2N$ is sharp for every $N$.
- C7/C8: for Courant number $\lambda<1$ the same scheme has an eigenmode decaying only at rate $\pi^2h^2/(4k(1-\lambda^2))+O(h^4)$, so uniform exponential decay fails in every norm (C7 formalized, C8 paper proof).
- C11: conversely, uniform decay persists when $1-\lambda\le\beta_0h^2$ for an explicit $\beta_0(k)>0$ (perturbation of the exact case).
- C12: the rate formula holds uniformly as $\lambda\uparrow1$, so uniform decay fails whenever $\lambda\to1$ with $N^2(1-\lambda)\to\infty$; with C11 the scale $h^2$ is sharp: uniform decay if $N^2(1-\lambda)\le\beta_0$, none if $N^2(1-\lambda)\to\infty$.
- C13/C14: along $\lambda=1-\beta h^2$ the spectral decay rate converges to the slowest decay rate $r_{KG}(\beta,k)$ of a boundary-damped Klein–Gordon equation with mass² $8\beta$ (sawtooth modes).
- C16/C17 (paper proofs; reviewed as correct in the review of handoff 0644; the explicit $\beta$-dependence of the constants was added later and is not yet reviewed): for every fixed $\beta$, the resolvent bound $\Delta t\|(w-A_h)^{-1}\|_{\mathcal E}\le K(\beta,k)=C_k(1+\beta)^2$ holds on the unit circle for all $\lambda\in[1-\beta h^2,1)$ and $N\ge\max\{2,\lceil20\beta\rceil\}$; hence $\|A_h^n\|_{\mathcal E}\le 2e^{-\omega t_n}$ with $\omega>0$ independent of $h$. With C12: for $\lambda\to1$, decay is uniform in $h$ (energy norm) iff $N^2(1-\lambda)$ stays bounded. The optimal uniform rate in norm (conjecturally $r_{KG}$, N3) is open.
- C19 (paper proof, not yet independently reviewed): for $\beta\ge\max\{130,1250/k^2\}$ the slowest Klein–Gordon rate satisfies $r_{KG}(\beta,k)\le1.26/(k\beta)$ (leading term $\pi^2/(8k\beta)$); hence the constant $K$ in C16 must grow at least like $0.79\,k\beta$.
- C20 (paper proof, not yet independently reviewed): every rate $\omega<1/K$ is an $h$-uniform decay rate in the energy norm (perturbation off the unit circle + C18).
- C21 (paper proof, not yet independently reviewed): for $|\rho|+4K\beta<1$ ($K=8(4+k)$) every rate $\omega<\omega_\beta=\frac12\log\frac1{|\rho|+4K\beta}=r_{\rm wave}-O(\beta)$ is $h$-uniform (comparison with the explicit resolvent at $\lambda=1$); hence $r_{KG}(\beta,k)\to r_{\rm wave}(k)$ as $\beta\to0$, and the strong form of N3 holds up to an $O(\beta)$ loss.
- C14b (formalized): Lemma 5.11(b) in separated-solution form, `CharFn.lean`.
- C9/C10: at Courant number one the exactness depends on the centred ghost-point closure; the first-order one-sided closure has decay rate $k\pi^2h^2/(4(1+k)^2)+O(h^3)$.

## Status

| Claim | Complete proof in paper | Lean status | Last passing build | Review |
|---|---|---|---|---|
| C0 (existence, explicit example) | yes (Lemma 2.1, Example 6.1) | formalized (existence only; uniqueness paper-only) | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C1 (transport/reflection, ghost closure) | yes (Lemma 3.1, §2) | formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C2 (dissipation identity) | yes (Theorem 3.2) | formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C3 ($E^{n+2N}=(\rho_0\rho_1)^2E^n$) | yes (Theorem 3.3) | formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C4 (uniform decay, exact rate) | yes (Corollary 3.4) | formalized (grid-index form; physical-time form is paper-only) | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C5 (finite-time extinction) | yes (Theorem 3.5) | formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C6 (continuous law) | yes (Proposition 3.6) | paper-only | – | correct (review of `132929f`, handoff 0023) |
| C7 (separated solutions, any Courant number) | yes (Lemma 5.1) | formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C8 (Courant number $<1$: decay rate $\le \pi^2h^2/(4k(1-\lambda^2))+O(h^4)$, no uniform decay) | yes (Theorem 5.2) | paper-only (algebraic step = C7) | – | correct (review of `132929f`, handoff 0023) |
| C9 (separated solutions, one-sided closure) | yes (Lemma 5.8) | formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C10 (one-sided closure at Courant number one: rate $k\pi^2h^2/(4(1+k)^2)+O(h^3)$) | yes (Theorem 5.9) | paper-only (algebraic step = C9) | – | correct (review of `132929f`, handoff 0023) |
| C11 (uniform decay persists if $1-\lambda\le\beta_0h^2$) | yes (Theorem 5.4) | paper-only; abstract perturbation core (steps (iii)–(iv)) formalized | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `132929f`, handoff 0023) |
| C12 (uniformly in $\lambda\uparrow1$: rate $\pi^2h^2/(4k(1-\lambda^2))+O(h^3/(1-\lambda^2)^{3/2})$; no uniform decay if $N^2(1-\lambda)\to\infty$) | yes (Theorem 5.6) | paper-only | – | correct (review of `132929f`, handoff 0023) |
| C13 (along $\lambda=1-\beta h^2$: $\limsup r_h\le$ slowest decay rate of boundary-damped Klein–Gordon, mass² $8\beta$) | yes (Theorem 5.10) | paper-only | – | correct (review of `132929f`, handoff 0023); Step 2 wording clarified since |
| C14a (energy identity and characteristic function for $\lambda<1$) | yes (Lemma 5.11) | partial: identity, monotonicity, lower bound, positive definiteness of (a) formalized (`EnergyL.lean`); rest paper-only | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct, Lean faithful (review of `ae950fe`; `energyL_definite` added after that review) |
| C14b (Lemma 5.11(b): characteristic function, separated-solution form) | yes (Lemma 5.11(b)) | formalized (`CharFn.lean`); the step 'eigenvector ⇔ separated solution' is paper-only | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | not yet reviewed |
| C14 (along $\lambda=1-\beta h^2$: spectral rate $r_h\to\min\{r_{\rm wave},r_{KG}\}=r_{KG}\in(0,\infty)$) | yes (Theorem 5.12) | paper-only | – | correct (review of `ae950fe`, checkpoint 0415); redundant $\min$ ($r_{KG}\le r_{\rm wave}$) now proved and stated |
| C15a (discrete Gearhart–Prüss with explicit constants; standard argument, no novelty claimed) | yes (Lemma 5.14) | paper-only | – | correct (reviews of `ff68745` and later; verified at `8fc521c`, final 0521) |
| C15 (uniform decay in norm ⇔ uniform scaled resolvent bound on the unit circle) | yes (Corollary 5.15) | paper-only | – | correct (reviews of `ff68745` and later; verified at `8fc521c`, final 0521) |
| C16a (real summation identities of Step 2 of Thm 5.16: energy identity, discrete Rellich identity, flip identity, weighted summation by parts) | yes (Theorem 5.16, Step 2) | formalized (real version; complex reduction paper-only) | [run 49840593653](https://github.com/OscarCheng1688/pde-wave-unit-courant-boundary-damping/actions/runs/49840593653) | correct (review of `5a2ab2f`, handoff 0644; minor wording issues fixed afterwards) |
| C16 ($h$-uniform resolvent bound on $|w|=1$ for $\lambda\in[1-\beta h^2,1)$, $N\ge\max\{2,\lceil20\beta\rceil\}$, constant $C_k(1+\beta)^2$) | yes (Theorem 5.16) | paper-only (identities checked numerically) | – | correct (review of `5a2ab2f`, handoff 0644; minor wording issues fixed afterwards); the explicit $\beta$-dependence ($N_0$, $C_k(1+\beta)^2$) was added later and is not yet reviewed |
| C17 (uniform exponential decay iff $N^2(1-\lambda)$ bounded, for $\lambda\to1$; some rate, not the optimal one) | yes (Corollary 5.17) | paper-only | – | correct (review of `5a2ab2f`, handoff 0644; minor wording issues fixed afterwards) |
| C18 (standard lemma: rate $\omega$ from a resolvent bound on $|w|=e^{-\omega\tau}$; reduces the optimal-rate part of N3) | yes (Lemma 5.19) | paper-only | – | correct (review of `5a2ab2f`, handoff 0644; minor wording issues fixed afterwards) |
| C19 (slow Klein–Gordon modes for large $\beta$: $r_{KG}\le1.26/(k\beta)$; resolvent constant $\ge0.79k\beta$) | yes (Proposition 5.21) | paper-only (numerical check `numerics/kg_large_beta.py`) | – | not yet reviewed |
| C20 (uniform decay in the energy norm at every rate $\omega<1/K$, $K$ the constant of C16) | yes (Corollary 5.23) | paper-only | – | not yet reviewed |
| C21 (small $\beta$: every rate $\omega<\omega_\beta=\frac12\log\frac1{|\rho|+4K\beta}$ is uniform; $r_{KG}(\beta,k)\ge\omega_\beta$, so $r_{KG}\to r_{\rm wave}$ as $\beta\to0$) | yes (Proposition 5.24) | paper-only | – | not yet reviewed |
| N1 (mode of C8 is the slowest) | no – numerical evidence and conjecture only | – | – | – |
| N2 (uniform decay iff $1-\lambda=O(h^2)$) | numerical evidence; now proved in the energy norm for $\lambda\to1$ as C17 (with C12) | – | – | – |
| N3 (crossover: uniform-in-$h$ bound on $\|A_h^n\|$ with the Klein–Gordon rate) | no – conjecture; its spectral part is proved as C13 + C14, and a uniform bound with some (non-optimal) rate as C17 | – | – | – |

The linked run built commit `97dfd5e`, the last commit that changes `lean/` (it adds `CharFn.lean`, C14b); later commits touch only documentation, the paper and the numerics scripts. Each handoff states the CI run of its own commit.

C14a and C14 were reviewed at `ae950fe` (checkpoint 0415) and `bf32501` (final 0430), C15a and C15 at `ff68745` (final 0444): correct, minor issues addressed since; the review of `8fc521c` (final 0521) verified the state of all claims. Review column: "correct (review of `132929f`)" means the independent review of commit `132929f` (checkpoint handoff 0023) found the paper proof correct and, where applicable, the Lean statement faithful (C0: existence only; C11: abstract core only), with minor presentational issues only (README review column, an implicit condition $h_\varepsilon\le h_K$ in Theorem 5.10 Step 2, a suggested reference arXiv:2603.21899); these were addressed afterwards. In that review the identity part of N3 was checked and the numerical evidence N1–N3 was reproduced; it remains numerical evidence.

## Numerics

`numerics/decay_rates.py` (numpy) prints the spectral decay rates of the scheme for Courant numbers 1, 0.9, 0.5; output in `numerics/decay_rates_k0.5.txt`; `numerics/closures.py` compares boundary closures at Courant number one (output `numerics/closures_k0.5.txt`); `numerics/uniform_check.py` checks Theorem 5.6 (output `numerics/uniform_check_k0.5.txt`); `numerics/crossover.py` explores $\lambda=1-\beta h^2$ and $\lambda=1-h$ (output `numerics/crossover_k0.5.txt`). Exploratory only. `numerics/kg_crossover.py` compares the rates for $\lambda=1-\beta h^2$ with the decay rate of the boundary-damped Klein–Gordon equation (conjecture N3; output `numerics/kg_crossover_k0.5.txt`). `numerics/kg_eigenmode_check.py` (Theorem 5.10) and `numerics/kg_limit_check.py` (Theorem 5.12; output `numerics/kg_limit_check.txt`) compare eigenvalues of the scheme with the Klein–Gordon characteristic function. `numerics/n3_norm_check.py` (output `numerics/n3_norm_check_k0.5.txt`) computes $\max_{t_n\le30}\|A_h^n\|_{\mathcal E}e^{\omega t_n}$ in the energy norm of Lemma 5.11 with $\omega=0.9r_*$ along $\lambda=1-\beta h^2$ (evidence for the remaining part of N3). `numerics/n3_resolvent_check.py` (output `numerics/n3_resolvent_check_k0.5.txt`) samples (with local refinement) $\Delta t\max_{|w|=1}\|(w-A_h)^{-1}\|_{\mathcal E}$, condition (ii) of Corollary 5.15; the reported values are lower bounds for the true maxima. `numerics/n3_inner_resolvent.py` (output `numerics/n3_inner_resolvent_k0.5.txt`) samples the resolvent on the circles $|w|=e^{-\omega\Delta t}$ (Remark 5.20). `numerics/c16_identities_check.py` (output `numerics/c16_identities_check.txt`) checks the algebraic identities used in the proof of Theorem 5.16 to rounding error and samples the resolvent bound also for $\lambda=1-\frac12\beta h^2$. All of this is exploratory numerical evidence, not proof. `numerics/kg_large_beta.py` checks Proposition 5.21 (C19) and computes $r_{KG}(\beta,k)$ for large $\beta$ (output `numerics/kg_large_beta.txt`); `numerics/riesz_check.py` computes the energy-norm condition number of the eigenvector matrix of $A_h$ along $\lambda=1-\beta h^2$ (Remark 5.20(c); output `numerics/riesz_check.txt`).

## Reproduce the Lean build

```
cd lean
lake exe cache get && lake build
```
