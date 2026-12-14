import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Discrete energy of the leapfrog scheme at a Courant number `lam ≤ 1` (Lemma 5.11 (a), C14a)

Real grid functions `u : ℕ → ℕ → ℝ`, `u n j ≈ u(n Δt, j h)`, grid `j = 0, …, M + 1`
(`N = M + 1`), Courant number `lam = Δt / h`, Dirichlet condition at `j = 0` and the centred
ghost-point closure of `u_x + k u_t = 0` at `j = N` (equations (5.1)–(5.2) of the paper):

* `u^n_0 = 0`;
* `u^{n+1}_j = 2 u^n_j - u^{n-1}_j + lam² (u^n_{j+1} - 2 u^n_j + u^n_{j-1})`, `1 ≤ j ≤ M`;
* `(1 + lam k) u^{n+1}_N = 2 (1 - lam²) u^n_N + 2 lam² u^n_{N-1} - (1 - lam k) u^{n-1}_N`.

With `‖p‖_w² = ∑_{j=1}^{N-1} p_j² + p_N² / 2` and
`a(u, v) = ∑_{j=0}^{N-1} (u_{j+1} - u_j) (v_{j+1} - v_j)`, the energy
`𝓔^{n+1/2} = ‖u^{n+1} - u^n‖_w² + lam² a(u^n, u^{n+1})` (here `energyL M lam u n`) satisfies

* `energyL_succ`:  `𝓔^{n+3/2} = 𝓔^{n+1/2} - (lam k / 2) (u^{n+2}_N - u^n_N)²`;
* `energyL_lower`: `𝓔^{n+1/2} ≥ (1 - lam²) ‖u^{n+1} - u^n‖_w² + (lam² / 4) a(s, s)`,
  `s = u^n + u^{n+1}` (no restriction on `lam` is needed for this inequality);
* `energyL_succ_le`: the energy is non-increasing if `lam ≥ 0`, `k ≥ 0`.
-/

namespace UnitCourant

open Finset

/-- The scheme at Courant number `lam` with real values (same equations as `IsSolutionL`). -/
structure IsSolutionLR (M : ℕ) (lam k : ℝ) (u : ℕ → ℕ → ℝ) : Prop where
  dirichlet : ∀ n, u n 0 = 0
  interior : ∀ n j, j < M →
    u (n + 1 + 1) (j + 1) = 2 * u (n + 1) (j + 1) - u n (j + 1)
      + lam ^ 2 * (u (n + 1) (j + 1 + 1) - 2 * u (n + 1) (j + 1) + u (n + 1) j)
  boundary : ∀ n,
    (1 + lam * k) * u (n + 1 + 1) (M + 1)
      = 2 * (1 - lam ^ 2) * u (n + 1) (M + 1) + 2 * lam ^ 2 * u (n + 1) M
        - (1 - lam * k) * u n (M + 1)

/-- The energy `𝓔^{n+1/2}` between time levels `n` and `n + 1`. -/
noncomputable def energyL (M : ℕ) (lam : ℝ) (u : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
    + (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 / 2
    + lam ^ 2 * ∑ j ∈ range (M + 1), (u n (j + 1) - u n j) * (u (n + 1) (j + 1) - u (n + 1) j)

/-- Summation by parts (with the half-weight boundary row). -/
theorem sbp_aux (M : ℕ) (f g1 g2 : ℕ → ℝ) :
    (∑ j ∈ range M, (f (j + 1 + 1) - 2 * f (j + 1) + f j) * (g1 (j + 1) - g2 (j + 1)))
      + (f M - f (M + 1)) * (g1 (M + 1) - g2 (M + 1))
      = -(∑ j ∈ range (M + 1),
            (f (j + 1) - f j) * ((g1 (j + 1) - g2 (j + 1)) - (g1 j - g2 j)))
        - (f 1 - f 0) * (g1 0 - g2 0) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

/-- **C14a (energy identity).** -/
theorem energyL_succ {M : ℕ} {lam k : ℝ} {u : ℕ → ℕ → ℝ} (h : IsSolutionLR M lam k u)
    (n : ℕ) :
    energyL M lam u (n + 1)
      = energyL M lam u n - lam * k / 2 * (u (n + 1 + 1) (M + 1) - u n (M + 1)) ^ 2 := by
  have h1 : (∑ j ∈ range M, (u (n + 1 + 1) (j + 1) - u (n + 1) (j + 1)) ^ 2)
      = (∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
        + lam ^ 2 * ∑ j ∈ range M,
            (u (n + 1) (j + 1 + 1) - 2 * u (n + 1) (j + 1) + u (n + 1) j)
              * (u (n + 1 + 1) (j + 1) - u n (j + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hi := h.interior n j (Finset.mem_range.mp hj)
    linear_combination (u (n + 1 + 1) (j + 1) - u n (j + 1)) * hi
  have h2 := sbp_aux M (u (n + 1)) (u (n + 1 + 1)) (u n)
  have h3 : (∑ j ∈ range (M + 1), (u (n + 1) (j + 1) - u (n + 1) j)
        * ((u (n + 1 + 1) (j + 1) - u n (j + 1)) - (u (n + 1 + 1) j - u n j)))
      = (∑ j ∈ range (M + 1), (u (n + 1) (j + 1) - u (n + 1) j)
          * (u (n + 1 + 1) (j + 1) - u (n + 1 + 1) j))
        - ∑ j ∈ range (M + 1), (u n (j + 1) - u n j) * (u (n + 1) (j + 1) - u (n + 1) j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hv0 : u (n + 1 + 1) 0 - u n 0 = 0 := by simp [h.dirichlet]
  have hb := h.boundary n
  unfold energyL
  linear_combination h1 + lam ^ 2 * h2 - lam ^ 2 * h3
    + ((u (n + 1 + 1) (M + 1) - u n (M + 1)) / 2) * hb
    - lam ^ 2 * (u (n + 1) 1 - u (n + 1) 0) * hv0

/-- **C14a (monotonicity).** -/
theorem energyL_succ_le {M : ℕ} {lam k : ℝ} {u : ℕ → ℕ → ℝ} (h : IsSolutionLR M lam k u)
    (hlam : 0 ≤ lam) (hk : 0 ≤ k) (n : ℕ) :
    energyL M lam u (n + 1) ≤ energyL M lam u n := by
  rw [energyL_succ h n]
  have h0 : 0 ≤ lam * k / 2 * (u (n + 1 + 1) (M + 1) - u n (M + 1)) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hlam hk) (by norm_num)) (sq_nonneg _)
  linarith

/-- **C14a (lower bound).** `𝓔^{n+1/2} ≥ (1 - lam²) ‖u^{n+1} - u^n‖_w² + (lam²/4) a(s, s)`
with `s = u^n + u^{n+1}`; only the Dirichlet values at `j = 0` are used. -/
theorem energyL_lower (M : ℕ) (lam : ℝ) (u : ℕ → ℕ → ℝ) (n : ℕ)
    (h0 : u n 0 = 0) (h1 : u (n + 1) 0 = 0) :
    (1 - lam ^ 2) * ((∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
        + (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 / 2)
      + lam ^ 2 / 4 * ∑ j ∈ range (M + 1),
          ((u n (j + 1) + u (n + 1) (j + 1)) - (u n j + u (n + 1) j)) ^ 2
      ≤ energyL M lam u n := by
  -- `a(p, p) ≤ 4 ‖p‖_w²` for `p = u^{n+1} - u^n`, which vanishes at `j = 0`
  have hle : (∑ j ∈ range (M + 1),
        ((u (n + 1) (j + 1) - u n (j + 1)) - (u (n + 1) j - u n j)) ^ 2)
      ≤ ∑ j ∈ range (M + 1),
          (2 * (u (n + 1) (j + 1) - u n (j + 1)) ^ 2 + 2 * (u (n + 1) j - u n j) ^ 2) := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg ((u (n + 1) (j + 1) - u n (j + 1)) + (u (n + 1) j - u n j))]
  have e1 : (∑ j ∈ range (M + 1),
        (2 * (u (n + 1) (j + 1) - u n (j + 1)) ^ 2 + 2 * (u (n + 1) j - u n j) ^ 2))
      = 4 * (∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
        + 2 * (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 + 2 * (u (n + 1) 0 - u n 0) ^ 2 := by
    have s1 : (∑ j ∈ range (M + 1), (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
        = (∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
          + (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 := Finset.sum_range_succ _ _
    have s2 : (∑ j ∈ range (M + 1), (u (n + 1) j - u n j) ^ 2)
        = (∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
          + (u (n + 1) 0 - u n 0) ^ 2 := Finset.sum_range_succ' _ _
    have s3 : (∑ j ∈ range (M + 1),
          (2 * (u (n + 1) (j + 1) - u n (j + 1)) ^ 2 + 2 * (u (n + 1) j - u n j) ^ 2))
        = 2 * (∑ j ∈ range (M + 1), (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
          + 2 * ∑ j ∈ range (M + 1), (u (n + 1) j - u n j) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    linear_combination s3 + 2 * s1 + 2 * s2
  have hp0 : (u (n + 1) 0 - u n 0) ^ 2 = 0 := by simp [h0, h1]
  have ha : (∑ j ∈ range (M + 1),
        ((u (n + 1) (j + 1) - u n (j + 1)) - (u (n + 1) j - u n j)) ^ 2)
      ≤ 4 * ((∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2)
        + (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 / 2) := by
    linarith [hle, e1, hp0]
  -- polarisation: `a(u, v) = (a(u+v, u+v) - a(v-u, v-u)) / 4`
  have hA : (∑ j ∈ range (M + 1), (u n (j + 1) - u n j) * (u (n + 1) (j + 1) - u (n + 1) j))
      = 1 / 4 * ((∑ j ∈ range (M + 1),
            ((u n (j + 1) + u (n + 1) (j + 1)) - (u n j + u (n + 1) j)) ^ 2)
          - ∑ j ∈ range (M + 1),
            ((u (n + 1) (j + 1) - u n (j + 1)) - (u (n + 1) j - u n j)) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hprod := mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr ha)
  unfold energyL
  rw [hA]
  nlinarith [hprod]

/-- The grid function of the example: `u^n_j = j (3/4)^n` (only `j = 0, 1` are used). -/
noncomputable def exL (n j : ℕ) : ℝ := (j : ℝ) * (3 / 4 : ℝ) ^ n

/-- Hypothesis check for C14a with a nonzero solution: `M = 0` (`N = 1`), `lam = 1/2`, `k = 2`,
`u^n_0 = 0`, `u^n_1 = (3/4)^n`. -/
theorem exL_isSolution : IsSolutionLR 0 (1 / 2) 2 exL ∧ exL 0 1 ≠ 0 := by
  refine ⟨⟨fun n => by simp [exL], fun n j hj => absurd hj (Nat.not_lt_zero j), fun n => ?_⟩, ?_⟩
  · simp only [exL]
    push_cast
    ring
  · simp [exL]

end UnitCourant
