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
* `energyL_succ_le`: the energy is non-increasing if `lam ≥ 0`, `k ≥ 0`;
* `energyL_definite`: for `0 < lam < 1` the energy vanishes (is `≤ 0`) only for the zero state.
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

/-- **C14a (definiteness).** For `0 < lam < 1` and Dirichlet values at `j = 0`, `𝓔^{n+1/2} ≤ 0`
forces `u^n_j = u^{n+1}_j = 0` for `0 ≤ j ≤ N`: the energy is a positive definite form. -/
theorem energyL_definite {M : ℕ} {lam : ℝ} {u : ℕ → ℕ → ℝ} {n : ℕ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h0 : u n 0 = 0) (h1 : u (n + 1) 0 = 0) (hE : energyL M lam u n ≤ 0) :
    ∀ j, j ≤ M + 1 → u n j = 0 ∧ u (n + 1) j = 0 := by
  have hlow := energyL_lower M lam u n h0 h1
  have hA0 : 0 ≤ ∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2 :=
    sum_nonneg fun j _ => sq_nonneg _
  have hB0 : 0 ≤ (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 := sq_nonneg _
  have hS0 : 0 ≤ ∑ j ∈ range (M + 1),
      ((u n (j + 1) + u (n + 1) (j + 1)) - (u n j + u (n + 1) j)) ^ 2 :=
    sum_nonneg fun j _ => sq_nonneg _
  set A := ∑ j ∈ range M, (u (n + 1) (j + 1) - u n (j + 1)) ^ 2 with hAdef
  set B := (u (n + 1) (M + 1) - u n (M + 1)) ^ 2 with hBdef
  set S := ∑ j ∈ range (M + 1),
      ((u n (j + 1) + u (n + 1) (j + 1)) - (u n j + u (n + 1) j)) ^ 2 with hSdef
  have hc1 : 0 < 1 - lam ^ 2 := by nlinarith
  have hc2 : 0 < lam ^ 2 / 4 := by have := pow_pos hl0 2; linarith
  have hAB0 : 0 ≤ A + B / 2 := by linarith
  have hX : (1 - lam ^ 2) * (A + B / 2) ≤ 0 := by linarith [mul_nonneg hc2.le hS0]
  have hX' : A + B / 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hc1 hc
    linarith
  have hSle : lam ^ 2 / 4 * S ≤ 0 := by linarith [mul_nonneg hc1.le hAB0]
  have hS' : S ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hc2 hc
    linarith
  have hAz : A = 0 := le_antisymm (by linarith) hA0
  have hBz : B = 0 := le_antisymm (by linarith) hB0
  have hSz : S = 0 := le_antisymm hS' hS0
  rw [hAdef] at hAz
  rw [hBdef] at hBz
  rw [hSdef] at hSz
  have hnnA : ∀ j ∈ range M, 0 ≤ (u (n + 1) (j + 1) - u n (j + 1)) ^ 2 :=
    fun j _ => sq_nonneg _
  have hnnS : ∀ j ∈ range (M + 1),
      0 ≤ ((u n (j + 1) + u (n + 1) (j + 1)) - (u n j + u (n + 1) j)) ^ 2 :=
    fun j _ => sq_nonneg _
  have hpA := (sum_eq_zero_iff_of_nonneg hnnA).mp hAz
  have hpS := (sum_eq_zero_iff_of_nonneg hnnS).mp hSz
  have hlast : u (n + 1) (M + 1) - u n (M + 1) = 0 := (pow_eq_zero_iff two_ne_zero).mp hBz
  intro j
  induction j with
  | zero => intro _; exact ⟨h0, h1⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    have hs : (u n (j + 1) + u (n + 1) (j + 1)) - (u n j + u (n + 1) j) = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (hpS j (mem_range.mpr (by omega)))
    have hp : u (n + 1) (j + 1) - u n (j + 1) = 0 := by
      rcases Nat.lt_or_ge j M with hjM | hjM
      · exact (pow_eq_zero_iff two_ne_zero).mp (hpA j (mem_range.mpr hjM))
      · have hjM' : j = M := by omega
        rw [hjM']
        exact hlast
    constructor <;> linarith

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

/-- A second example with an interior point: `M = 1` (`N = 2`), `lam = 1/2`, `k = 7/6`,
`u^n_j = j² (1/2)^n` (a separated solution `z^n φ_j` with `z = 1/2`, `φ = (0, 1, 4)`). -/
noncomputable def exL2 (n j : ℕ) : ℝ := (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n

theorem exL2_isSolution : IsSolutionLR 1 (1 / 2) (7 / 6) exL2 ∧ exL2 0 2 ≠ 0 := by
  refine ⟨⟨fun n => by simp [exL2], fun n j hj => ?_, fun n => ?_⟩, ?_⟩
  · obtain rfl : j = 0 := by omega
    simp only [exL2]
    push_cast
    ring
  · simp only [exL2]
    push_cast
    ring
  · norm_num [exL2]

end UnitCourant
