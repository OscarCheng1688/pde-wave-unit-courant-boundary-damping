import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summation identities behind the uniform resolvent bound (Theorem 5.16, Step 2; C16a)

Real sequences `q : ℕ → ℝ` with `q 0 = 0` (the Dirichlet node), `N = M + 1` nodes `1, …, N`.
With `F_j = q_{j+1} + q_{j-1} - 2 c q_j` (`1 ≤ j ≤ N - 1`) and
`a(q) = ∑_{j=0}^{N-1} (q_{j+1} - q_j)²`:

* `energy_sbp`: `∑_{j=1}^{N-1} F_j q_j = -a(q) + (q_N - q_{N-1}) q_N + 2 (1 - c) ∑_{j=1}^{N-1} q_j²`;
* `rellich_identity` (discrete Rellich identity, multiplier `j (q_{j+1} - q_{j-1})`):
  `∑_{j=1}^{N-1} j F_j (q_{j+1} - q_{j-1}) = -2 (1 - c) ∑_{j=1}^{N} q_j² - c a(q)
     + N q_{N-1}² + (N + 1 - c) q_N² - 2 c N q_{N-1} q_N`;
* `flip_identity`: `a(q) + ∑_{j=0}^{N-1} (q_{j+1} + q_j)² = 4 (∑_{j=1}^{N-1} q_j² + q_N² / 2)`
  (the second sum is `a((-1)^j q_j)`);
* `weighted_sbp` (used in Step 4(c)): for `e 0 = 0`,
  `∑_{j=1}^{N-1} j s_j (e_{j+1} - e_{j-1}) = ∑_{j=1}^{N-1} ((j-1) s_{j-1} - (j+1) s_{j+1}) e_j
     + N s_N e_{N-1} + (N-1) s_{N-1} e_N`.

The paper uses these identities for complex vectors with `Re (x * conj y)` in place of `x * y`.
Since `c` is real, the complex versions are the sums of the real versions applied to the real
and imaginary parts (`Re (x * conj y) = Re x * Re y + Im x * Im y`); this reduction is not
formalised. In Lean the index `j` of the paper is `j + 1`, with `j ∈ range M`.
-/

namespace UnitCourant

open Finset

/-- **C16a.** Summation by parts for the Helmholtz-type operator (real version). -/
theorem energy_sbp (c : ℝ) (q : ℕ → ℝ) (hq : q 0 = 0) (M : ℕ) :
    ∑ j ∈ range M, (q (j + 1 + 1) + q j - 2 * c * q (j + 1)) * q (j + 1)
      = -(∑ j ∈ range (M + 1), (q (j + 1) - q j) ^ 2)
        + (q (M + 1) - q M) * q (M + 1)
        + 2 * (1 - c) * ∑ j ∈ range M, q (j + 1) ^ 2 := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq]
    ring
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

/-- **C16a.** Discrete Rellich identity (real version). -/
theorem rellich_identity (c : ℝ) (q : ℕ → ℝ) (hq : q 0 = 0) (M : ℕ) :
    ∑ j ∈ range M, ((j : ℝ) + 1) * (q (j + 1 + 1) + q j - 2 * c * q (j + 1))
        * (q (j + 1 + 1) - q j)
      = -2 * (1 - c) * (∑ j ∈ range (M + 1), q (j + 1) ^ 2)
        - c * (∑ j ∈ range (M + 1), (q (j + 1) - q j) ^ 2)
        + ((M : ℝ) + 1) * q M ^ 2 + ((M : ℝ) + 2 - c) * q (M + 1) ^ 2
        - 2 * c * ((M : ℝ) + 1) * q M * q (M + 1) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq, Nat.cast_zero]
    ring
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    push_cast
    linear_combination ih

/-- **C16a.** `a(q) + a((-1)^j q_j) = 4 ‖q‖_w²` (real version). -/
theorem flip_identity (q : ℕ → ℝ) (hq : q 0 = 0) (M : ℕ) :
    (∑ j ∈ range (M + 1), (q (j + 1) - q j) ^ 2) + (∑ j ∈ range (M + 1), (q (j + 1) + q j) ^ 2)
      = 4 * ((∑ j ∈ range M, q (j + 1) ^ 2) + q (M + 1) ^ 2 / 2) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq]
    ring
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

/-- **C16a.** Weighted summation by parts used in Step 4(c) (real version). -/
theorem weighted_sbp (s e : ℕ → ℝ) (he : e 0 = 0) (M : ℕ) :
    ∑ j ∈ range M, ((j : ℝ) + 1) * s (j + 1) * (e (j + 1 + 1) - e j)
      = (∑ j ∈ range M, ((j : ℝ) * s j - ((j : ℝ) + 2) * s (j + 1 + 1)) * e (j + 1))
        + ((M : ℝ) + 1) * s (M + 1) * e M + (M : ℝ) * s M * e (M + 1) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he, Nat.cast_zero]
    ring
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    push_cast
    linear_combination ih

/-- The hypothesis `q 0 = 0` is satisfiable by a nonzero sequence. -/
example : ∃ q : ℕ → ℝ, q 0 = 0 ∧ q 1 ≠ 0 := ⟨fun j => (j : ℝ), by simp, by simp⟩

/-- Instances of the identities for `q j = j`, `c = 1/3`, `N = 4`. -/
example := rellich_identity (1 / 3) (fun j => (j : ℝ)) (by simp) 3
example := energy_sbp (1 / 3) (fun j => (j : ℝ)) (by simp) 3

end UnitCourant
