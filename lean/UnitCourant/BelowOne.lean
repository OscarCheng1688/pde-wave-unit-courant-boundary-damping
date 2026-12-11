import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Separated solutions of the leapfrog scheme at a general Courant number

Courant number `lam = Δt / h`, grid `j = 0, …, M + 1` (`N = M + 1`), Dirichlet condition at
`j = 0` and the centred ghost-point closure of `u_x + k u_t = 0` at `j = N`:

* `u^n_0 = 0`;
* `u^{n+1}_j = 2 u^n_j - u^{n-1}_j + lam² (u^n_{j+1} - 2 u^n_j + u^n_{j-1})`, `1 ≤ j ≤ M`;
* `(1 + lam k) u^{n+1}_N = 2 (1 - lam²) u^n_N + 2 lam² u^n_{N-1} - (1 - lam k) u^{n-1}_N`.

Lemma C7 of the paper: if `z, θ ∈ ℂ` satisfy the dispersion relation
`z² + 1 = (2 - 2 lam² (1 - cos θ)) z` and the boundary relation
`2 lam z sin θ cos (N θ) + k (z² - 1) sin (N θ) = 0`, then `u^n_j = z^n sin (j θ)` is a
(complex-valued) solution.  The existence of nontrivial roots with the asymptotics of
Theorem C8 is proved in the paper only.
-/

namespace UnitCourant

/-- The scheme at Courant number `lam` (complex-valued grid functions). -/
structure IsSolutionL (M : ℕ) (lam k : ℝ) (u : ℕ → ℕ → ℂ) : Prop where
  dirichlet : ∀ n, u n 0 = 0
  interior : ∀ n j, j < M →
    u (n + 1 + 1) (j + 1) = 2 * u (n + 1) (j + 1) - u n (j + 1)
      + (lam : ℂ) ^ 2 * (u (n + 1) (j + 1 + 1) - 2 * u (n + 1) (j + 1) + u (n + 1) j)
  boundary : ∀ n,
    (1 + (lam : ℂ) * k) * u (n + 1 + 1) (M + 1)
      = 2 * (1 - (lam : ℂ) ^ 2) * u (n + 1) (M + 1) + 2 * (lam : ℂ) ^ 2 * u (n + 1) M
        - (1 - (lam : ℂ) * k) * u n (M + 1)

/-- The separated grid function `u^n_j = z^n sin (j θ)`. -/
noncomputable def sepSol (z θ : ℂ) (n j : ℕ) : ℂ := z ^ n * Complex.sin ((j : ℂ) * θ)

theorem sin_three_term (θ : ℂ) (j : ℕ) :
    Complex.sin (((j + 1 + 1 : ℕ) : ℂ) * θ) + Complex.sin ((j : ℂ) * θ)
      = 2 * Complex.cos θ * Complex.sin (((j + 1 : ℕ) : ℂ) * θ) := by
  have h1 : ((j + 1 + 1 : ℕ) : ℂ) * θ = ((j + 1 : ℕ) : ℂ) * θ + θ := by push_cast; ring
  have h2 : (j : ℂ) * θ = ((j + 1 : ℕ) : ℂ) * θ - θ := by push_cast; ring
  rw [h1, h2, Complex.sin_add, Complex.sin_sub]
  ring

theorem sin_pred_step (θ : ℂ) (M : ℕ) :
    Complex.sin ((M : ℂ) * θ) = Complex.sin (((M + 1 : ℕ) : ℂ) * θ) * Complex.cos θ
      - Complex.cos (((M + 1 : ℕ) : ℂ) * θ) * Complex.sin θ := by
  have h : (M : ℂ) * θ = ((M + 1 : ℕ) : ℂ) * θ - θ := by push_cast; ring
  rw [h, Complex.sin_sub]

/-- **C7. Separated solutions.** -/
theorem sepSol_isSolution (M : ℕ) (lam k : ℝ) (z θ : ℂ)
    (hD : z ^ 2 + 1 = (2 - 2 * (lam : ℂ) ^ 2 * (1 - Complex.cos θ)) * z)
    (hB : 2 * (lam : ℂ) * z * Complex.sin θ * Complex.cos (((M + 1 : ℕ) : ℂ) * θ)
      + (k : ℂ) * (z ^ 2 - 1) * Complex.sin (((M + 1 : ℕ) : ℂ) * θ) = 0) :
    IsSolutionL M lam k (sepSol z θ) where
  dirichlet n := by simp [sepSol]
  interior n j _ := by
    simp only [sepSol]
    linear_combination (z ^ n * Complex.sin (((j + 1 : ℕ) : ℂ) * θ)) * hD
      - ((lam : ℂ) ^ 2 * z ^ (n + 1)) * sin_three_term θ j
  boundary n := by
    simp only [sepSol]
    linear_combination (z ^ n * Complex.sin (((M + 1 : ℕ) : ℂ) * θ)) * hD
      + ((lam : ℂ) * z ^ n) * hB - (2 * (lam : ℂ) ^ 2 * z ^ (n + 1)) * sin_pred_step θ M

/-- Hypothesis check for C7 with a nontrivial solution: `lam = 1`, `k = 0`, `N = 1`,
`θ = π/2`, `z = i`; then `u^0_1 = sin (π/2) = 1 ≠ 0`. -/
theorem sepSol_example :
    IsSolutionL 0 1 0 (sepSol Complex.I ((Real.pi : ℂ) / 2)) ∧
      sepSol Complex.I ((Real.pi : ℂ) / 2) 0 1 ≠ 0 := by
  refine ⟨sepSol_isSolution 0 1 0 Complex.I ((Real.pi : ℂ) / 2) ?_ ?_, ?_⟩
  · simp [Complex.cos_pi_div_two]
  · simp [Complex.cos_pi_div_two]
  · simp [sepSol, Complex.sin_pi_div_two]

/-! ## Courant number one with the backward one-sided closure

`(u^{n+1}_N - u^{n+1}_{N-1})/h + k (u^{n+1}_N - u^n_N)/Δt = 0` with `Δt = h`, i.e.
`(1 + k) u^{n+1}_N = u^{n+1}_{N-1} + k u^n_N`. -/

/-- The scheme at Courant number one with the backward one-sided boundary closure. -/
structure IsSolutionBack (M : ℕ) (k : ℝ) (u : ℕ → ℕ → ℂ) : Prop where
  dirichlet : ∀ n, u n 0 = 0
  interior : ∀ n j, j < M →
    u (n + 1 + 1) (j + 1) = u (n + 1) (j + 1 + 1) + u (n + 1) j - u n (j + 1)
  boundary : ∀ n,
    (1 + (k : ℂ)) * u (n + 1) (M + 1) = u (n + 1) M + (k : ℂ) * u n (M + 1)

/-- **C9. Separated solutions for the backward closure.** If `z² + 1 = 2 z cos θ` and
`(1 + k) z sin (N θ) = z sin ((N - 1) θ) + k sin (N θ)`, then `z^n sin (j θ)` is a solution. -/
theorem sepSol_isSolutionBack (M : ℕ) (k : ℝ) (z θ : ℂ)
    (hD : z ^ 2 + 1 = 2 * Complex.cos θ * z)
    (hB : (1 + (k : ℂ)) * z * Complex.sin (((M + 1 : ℕ) : ℂ) * θ)
      = z * Complex.sin ((M : ℂ) * θ) + (k : ℂ) * Complex.sin (((M + 1 : ℕ) : ℂ) * θ)) :
    IsSolutionBack M k (sepSol z θ) where
  dirichlet n := by simp [sepSol]
  interior n j _ := by
    simp only [sepSol]
    linear_combination (z ^ n * Complex.sin (((j + 1 : ℕ) : ℂ) * θ)) * hD
      - z ^ (n + 1) * sin_three_term θ j
  boundary n := by
    simp only [sepSol]
    linear_combination z ^ n * hB

/-- Hypothesis check for C9 with a nontrivial damped solution: `k = 1`, `N = 1`, `z = 1/2`,
and `θ` any complex number with `cos θ = 5/4`; then `u^0_1 = sin θ ≠ 0`. -/
theorem sepSolBack_example :
    ∃ θ : ℂ, IsSolutionBack 0 1 (sepSol (1 / 2) θ) ∧ sepSol (1 / 2) θ 0 1 ≠ 0 := by
  obtain ⟨θ, hθ⟩ := Complex.cos_surjective (5 / 4)
  refine ⟨θ, sepSol_isSolutionBack 0 1 (1 / 2) θ ?_ ?_, ?_⟩
  · rw [hθ]; norm_num
  · norm_num
  · simp only [sepSol, pow_zero, one_mul, Nat.cast_one]
    intro h
    have h2 := Complex.sin_sq_add_cos_sq θ
    rw [h, hθ] at h2
    norm_num at h2

end UnitCourant
