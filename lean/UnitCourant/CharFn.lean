import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import UnitCourant.BelowOne

/-!
# The characteristic function of the scheme at Courant number `lam` (Lemma 5.11 (b), C14b)

Scheme (5.1)–(5.2) of the paper with complex values (`IsSolutionL`, file `BelowOne.lean`):
grid `j = 0, …, M + 1` (`N = M + 1`), Dirichlet condition at `j = 0`, interior leapfrog
equations for `1 ≤ j ≤ M` and the centred ghost-point closure of `u_x + k u_t = 0` at `j = N`.

For `z ≠ 0` the number `c = c(z) = 1 - (2 - z - z⁻¹) / (2 lam²)` is characterised (for `lam ≠ 0`)
by `z² + 1 = (2 - 2 lam² + 2 lam² c) z`.  Let `φ_0 = 0`, `φ_1 = 1`, `φ_{j+2} = 2 c φ_{j+1} - φ_j`
(`phiSeq c`; `φ_j = U_{j-1}(c)`, Chebyshev polynomials of the second kind, `phiSeq_eq_U`), and

  `charB = 2 lam² z (c φ_N - φ_{N-1}) + lam k (z² - 1) φ_N`.

* `charfn_iff`: there is a separated solution `u^n_j = z^n φ_j` with `φ_j ≠ 0` for some
  `j ≤ N` if and only if `charB = 0`.  (In the paper, `z ≠ 0` is an eigenvalue of the one-step
  map `A_h` iff such a separated solution exists: the first `N` components of `A_h (x, y)` are `y`,
  so eigenvectors have the form `(φ, z φ)`, and `(φ, z φ)` is an eigenvector iff `z^n φ` solves
  the scheme.  That step is not formalised.)
* `charB_eq`: `charB = lam · Φ(z)` with `Φ(z) = 2 lam z T_N(c) + k (z² - 1) U_{N-1}(c)`
  (`charPhi`), the characteristic function of Lemma 5.11 (b).
* `charfn_example`: the hypotheses are satisfiable with `charB = 0` (`N = 1`, `lam = 1`, `k = 0`,
  `z = i`, `c = 0`), so the equivalence is not vacuous.
-/

namespace UnitCourant

open Polynomial

/-- `φ_0 = 0`, `φ_1 = 1`, `φ_{j+2} = 2 c φ_{j+1} - φ_j`; so `φ_j = U_{j-1}(c)`. -/
noncomputable def phiSeq (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | (j + 2) => 2 * c * phiSeq c (j + 1) - phiSeq c j

theorem phiSeq_zero (c : ℂ) : phiSeq c 0 = 0 := by
  simp [phiSeq]

theorem phiSeq_one (c : ℂ) : phiSeq c 1 = 1 := by
  simp [phiSeq]

theorem phiSeq_succ_succ (c : ℂ) (j : ℕ) :
    phiSeq c (j + 1 + 1) = 2 * c * phiSeq c (j + 1) - phiSeq c j := by
  first
  | rfl
  | simp [phiSeq]

/-- `φ_j = U_{j-1}(c)` (Chebyshev polynomial of the second kind, integer index). -/
theorem phiSeq_eq_U (c : ℂ) (j : ℕ) :
    phiSeq c j = (Chebyshev.U ℂ ((j : ℤ) - 1)).eval c := by
  have key : ∀ i : ℕ, phiSeq c i = (Chebyshev.U ℂ ((i : ℤ) - 1)).eval c ∧
      phiSeq c (i + 1) = (Chebyshev.U ℂ (((i + 1 : ℕ) : ℤ) - 1)).eval c := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [phiSeq_zero]
        have e : (((0 : ℕ) : ℤ) - 1) = -1 := by omega
        rw [e, Chebyshev.U_neg_one, eval_zero]
      · have e : (((0 + 1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [e, Chebyshev.U_zero, eval_one]
        exact phiSeq_one c
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h := Chebyshev.U_add_two ℂ ((i : ℤ) - 1)
      have e1 : (((i + 1 + 1 : ℕ) : ℤ) - 1) = ((i : ℤ) - 1) + 2 := by omega
      have e2 : (((i + 1 : ℕ) : ℤ) - 1) = ((i : ℤ) - 1) + 1 := by omega
      rw [e1, h, phiSeq_succ_succ, ih.1, ih.2, e2]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
  exact (key j).1

/-- The boundary expression `2 lam² z (c φ_N - φ_{N-1}) + lam k (z² - 1) φ_N`, `N = M + 1`. -/
noncomputable def charB (M : ℕ) (lam k : ℝ) (z c : ℂ) : ℂ :=
  2 * (lam : ℂ) ^ 2 * z * (c * phiSeq c (M + 1) - phiSeq c M)
    + (lam : ℂ) * k * (z ^ 2 - 1) * phiSeq c (M + 1)

/-- The characteristic function `Φ(z) = 2 lam z T_N(c) + k (z² - 1) U_{N-1}(c)` of Lemma 5.11 (b),
written with `c` as a separate variable. -/
noncomputable def charPhi (M : ℕ) (lam k : ℝ) (z c : ℂ) : ℂ :=
  2 * (lam : ℂ) * z * (Chebyshev.T ℂ ((M : ℤ) + 1)).eval c
    + (k : ℂ) * (z ^ 2 - 1) * (Chebyshev.U ℂ (M : ℤ)).eval c

/-- `charB = lam · Φ`, by `T_N = X U_{N-1} - U_{N-2}`. -/
theorem charB_eq (M : ℕ) (lam k : ℝ) (z c : ℂ) :
    charB M lam k z c = (lam : ℂ) * charPhi M lam k z c := by
  have hT := Chebyshev.T_eq_X_mul_U_sub_U ℂ ((M : ℤ) - 1)
  have e3 : (M : ℤ) - 1 + 2 = (M : ℤ) + 1 := by omega
  have e4 : (M : ℤ) - 1 + 1 = (M : ℤ) := by omega
  rw [e3, e4] at hT
  have e : (((M + 1 : ℕ) : ℤ) - 1) = (M : ℤ) := by omega
  unfold charB charPhi
  rw [phiSeq_eq_U c (M + 1), phiSeq_eq_U c M, e, hT]
  simp only [eval_sub, eval_mul, eval_X]
  ring

/-- **C14b (Lemma 5.11 (b), separated-solution form).**  Let `lam ≠ 0`, `z ≠ 0`, and let `c`
satisfy `z² + 1 = (2 - 2 lam² + 2 lam² c) z` (i.e. `c = c(z)`).  Then the scheme has a solution
`u^n_j = z^n φ_j` with `φ_j ≠ 0` for some `j ≤ N` if and only if `charB = 0`
(equivalently, by `charB_eq`, `Φ(z) = 0`). -/
theorem charfn_iff (M : ℕ) (lam k : ℝ) (hlam : lam ≠ 0) (z c : ℂ) (hz : z ≠ 0)
    (hc : z ^ 2 + 1 = (2 - 2 * (lam : ℂ) ^ 2 + 2 * (lam : ℂ) ^ 2 * c) * z) :
    (∃ φ : ℕ → ℂ, (∃ j, j ≤ M + 1 ∧ φ j ≠ 0) ∧
        IsSolutionL M lam k (fun n j => z ^ n * φ j)) ↔ charB M lam k z c = 0 := by
  have hl2 : (lam : ℂ) ^ 2 * z ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hlam)) hz
  constructor
  · rintro ⟨φ, ⟨j0, hj0, hφj0⟩, hsol⟩
    have h0 : φ 0 = 0 := by
      have h := hsol.dirichlet 0
      simpa using h
    have hrec : ∀ j, j < M → φ (j + 1 + 1) = 2 * c * φ (j + 1) - φ j := by
      intro j hj
      have hI := hsol.interior 0 j hj
      try dsimp only at hI
      have hT : (lam : ℂ) ^ 2 * z * (φ (j + 1 + 1) - 2 * c * φ (j + 1) + φ j) = 0 := by
        linear_combination φ (j + 1) * hc - hI
      have h' := (mul_eq_zero.mp hT).resolve_left hl2
      linear_combination h'
    have hind : ∀ j, j ≤ M → φ j = φ 1 * phiSeq c j ∧ φ (j + 1) = φ 1 * phiSeq c (j + 1) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨?_, ?_⟩
        · rw [h0, phiSeq_zero, mul_zero]
        · rw [zero_add, phiSeq_one, mul_one]
      | succ j ih =>
        intro hj
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        refine ⟨ih2, ?_⟩
        rw [hrec j (by omega), phiSeq_succ_succ, ih1, ih2]
        ring
    have h1 : φ 1 ≠ 0 := by
      intro h1
      apply hφj0
      rcases Nat.lt_or_ge j0 (M + 1) with h | h
      · rw [(hind j0 (by omega)).1, h1, zero_mul]
      · have hj : j0 = M + 1 := by omega
        rw [hj, (hind M le_rfl).2, h1, zero_mul]
    have hB := hsol.boundary 0
    try dsimp only at hB
    have hbd : 2 * (lam : ℂ) ^ 2 * z * (c * φ (M + 1) - φ M)
        + (lam : ℂ) * k * (z ^ 2 - 1) * φ (M + 1) = 0 := by
      linear_combination hB - φ (M + 1) * hc
    have hM := hind M le_rfl
    rw [hM.1, hM.2] at hbd
    have key : φ 1 * charB M lam k z c = 0 := by
      unfold charB
      linear_combination hbd
    exact (mul_eq_zero.mp key).resolve_left h1
  · intro hB
    refine ⟨phiSeq c, ⟨1, by omega, by rw [phiSeq_one]; exact one_ne_zero⟩, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n
      try dsimp only
      rw [phiSeq_zero, mul_zero]
    · intro n j _
      try dsimp only
      linear_combination (z ^ n * phiSeq c (j + 1)) * hc
        + (-(lam : ℂ) ^ 2 * z ^ (n + 1)) * phiSeq_succ_succ c j
    · intro n
      try dsimp only
      unfold charB at hB
      linear_combination (z ^ n * phiSeq c (M + 1)) * hc + z ^ n * hB

/-- Hypothesis check for `charfn_iff` with `charB = 0`: `N = 1`, `lam = 1`, `k = 0`, `z = i`,
`c = 0`; the equivalence then produces a nonzero separated solution. -/
theorem charfn_example :
    ∃ φ : ℕ → ℂ, (∃ j, j ≤ 0 + 1 ∧ φ j ≠ 0) ∧
      IsSolutionL 0 1 0 (fun n j => Complex.I ^ n * φ j) := by
  have hc : Complex.I ^ 2 + 1
      = (2 - 2 * ((1 : ℝ) : ℂ) ^ 2 + 2 * ((1 : ℝ) : ℂ) ^ 2 * 0) * Complex.I := by
    rw [Complex.I_sq, Complex.ofReal_one]
    ring
  refine (charfn_iff 0 1 0 one_ne_zero Complex.I 0 Complex.I_ne_zero hc).mpr ?_
  unfold charB
  rw [Complex.ofReal_zero, phiSeq_zero]
  ring

/-- An instance in the paper's parameter range (`N = 1`, `lam = 1/2`, `k = 1`): `z = 2`, with
`c = c(2) = 2`, admits no nonzero separated solution, because `charB = 7/2 ≠ 0`.  So the
right-hand side of `charfn_iff` can be false, and the equivalence is not trivial. -/
theorem charfn_example_not_eigen :
    ¬ ∃ φ : ℕ → ℂ, (∃ j, j ≤ 0 + 1 ∧ φ j ≠ 0) ∧
      IsSolutionL 0 (1 / 2) 1 (fun n j => (2 : ℂ) ^ n * φ j) := by
  have hc : (2 : ℂ) ^ 2 + 1
      = (2 - 2 * (((1 / 2 : ℝ)) : ℂ) ^ 2 + 2 * (((1 / 2 : ℝ)) : ℂ) ^ 2 * 2) * 2 := by
    push_cast
    norm_num
  rw [charfn_iff 0 (1 / 2) 1 (by norm_num) 2 2 two_ne_zero hc]
  simp only [charB, zero_add, phiSeq_one, phiSeq_zero]
  push_cast
  norm_num

end UnitCourant
