import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Abstract core of Proposition 5.24, steps 2–3 (C21a)

Proposition 5.24 of the paper compares the one-step map `B = A_λ` (Courant number `λ < 1`) with
the exact map `A = A_1` at Courant number one.  In characteristic variables `A_1` is a weighted
cyclic shift `T` on `2N` slots with weights of modulus `≤ 1` and `T ^ (2N) = -ρ`
(step 1 of the proof, paper only).  Steps 2–3 only use

* `T ^ p = -ρ • 1` and `‖T ^ n‖ ≤ 1` for all `n` (here `p = 2N`),
* `|ρ| |w|⁻ᵖ < 1`,
* `‖B - T‖ · Q ≤ 1/2`, where `Q` bounds the explicit resolvent norm
  `(∑_{n<p} |w|^{-(n+1)}) / (1 - |ρ| |w|^{-p})`.

They are proved here in an arbitrary normed `ℂ`-algebra `R` (for the perturbation step we also
assume that geometric series are summable in `R`, e.g. `R` complete, such as the operators on a
finite-dimensional normed space).

* `resolvent_telescope_left`, `resolvent_telescope_right`:
  `(w • 1 - T) * ∑_{n<p} w^{-(n+1)} • T ^ n = 1 - w^{-p} • T ^ p` and the same on the right.
* `cyclic_resolvent` (step 2): if `T ^ p = -ρ • 1`, `‖T ^ n‖ ≤ 1` and `|ρ| |w|^{-p} < 1`, then
  `w • 1 - T` has a two-sided inverse `S` with
  `‖S‖ ≤ (∑_{n<p} |w|^{-(n+1)}) / (1 - |ρ| |w|^{-p})`.
* `inverse_perturb` (Neumann step): if `a S = S a = 1` and `‖(a - b) S‖ ≤ 1/2`, then `b` has a
  two-sided inverse `X` with `‖X‖ ≤ 2 ‖S‖`.
* `cyclic_perturb_resolvent` (step 3): combination; `w • 1 - B` has a two-sided inverse of norm
  `≤ 2 Q`.
* `cyclic_perturb_example`: the hypotheses of `cyclic_perturb_resolvent` are satisfiable.

The concrete inputs (step 1: `A_1` is conjugate to the cyclic shift by an isometry; the bound
`‖A_λ - A_1‖ ≤ K (1 - λ) N` from step (ii) of Theorem 5.4; the estimate
`∑_{n<2N} |w|^{-(n+1)} ≤ 2N e^{2ω}` for `|w| ≥ e^{-ωΔt}`; step 4, norm change and Lemma 5.19)
are not formalised.
-/

namespace UnitCourant

variable {R : Type*} [NormedRing R]

theorem uc_mul_inv_pow_succ (w : ℂ) (hw : w ≠ 0) (p : ℕ) : w * w⁻¹ ^ (p + 1) = w⁻¹ ^ p := by
  rw [pow_succ, mul_comm w, mul_assoc, inv_mul_cancel₀ hw, mul_one]

/-- Telescoping identity (left). -/
theorem resolvent_telescope_left [NormedAlgebra ℂ R] (T : R) (w : ℂ) (hw : w ≠ 0) (p : ℕ) :
    (w • (1 : R) - T) * ∑ n ∈ Finset.range p, (w⁻¹ ^ (n + 1)) • T ^ n
      = 1 - (w⁻¹ ^ p) • T ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_smul, ← pow_succ', uc_mul_inv_pow_succ w hw p]
    abel

/-- Telescoping identity (right). -/
theorem resolvent_telescope_right [NormedAlgebra ℂ R] (T : R) (w : ℂ) (hw : w ≠ 0) (p : ℕ) :
    (∑ n ∈ Finset.range p, (w⁻¹ ^ (n + 1)) • T ^ n) * (w • (1 : R) - T)
      = 1 - (w⁻¹ ^ p) • T ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_smul_comm, mul_one,
      smul_mul_assoc, smul_smul, ← pow_succ, uc_mul_inv_pow_succ w hw p]
    abel

/-- **Step 2 of Proposition 5.24 (abstract form).**  If `T ^ p = -ρ • 1`, `‖T ^ n‖ ≤ 1` for all
`n` and `|ρ| |w|^{-p} < 1`, then `w • 1 - T` is invertible, with an explicit inverse of norm at
most `(∑_{n<p} |w|^{-(n+1)}) / (1 - |ρ| |w|^{-p})`. -/
theorem cyclic_resolvent [NormedAlgebra ℂ R] (T : R) (p : ℕ) (ρ w : ℂ) (hw : w ≠ 0)
    (hTp : T ^ p = (-ρ) • (1 : R)) (hT : ∀ n, ‖T ^ n‖ ≤ 1)
    (hd : ‖ρ‖ * ‖w‖⁻¹ ^ p < 1) :
    ∃ S : R, (w • (1 : R) - T) * S = 1 ∧ S * (w • (1 : R) - T) = 1 ∧
      ‖S‖ ≤ (∑ n ∈ Finset.range p, ‖w‖⁻¹ ^ (n + 1)) / (1 - ‖ρ‖ * ‖w‖⁻¹ ^ p) := by
  have hdn : 1 - ‖ρ‖ * ‖w‖⁻¹ ^ p ≤ ‖1 + ρ * w⁻¹ ^ p‖ := by
    have h1 := norm_add_le (1 + ρ * w⁻¹ ^ p) (-(ρ * w⁻¹ ^ p))
    rw [add_neg_cancel_right, norm_neg, norm_mul ρ (w⁻¹ ^ p), norm_pow w⁻¹ p, norm_inv w,
      norm_one] at h1
    linarith
  have hpos : 0 < 1 - ‖ρ‖ * ‖w‖⁻¹ ^ p := by linarith
  have hd0 : (1 + ρ * w⁻¹ ^ p) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdn
    linarith
  have hkey : 1 - (w⁻¹ ^ p) • T ^ p = (1 + ρ * w⁻¹ ^ p) • (1 : R) := by
    rw [hTp, smul_smul, add_smul, one_smul]
    have e : w⁻¹ ^ p * -ρ = -(ρ * w⁻¹ ^ p) := by ring
    rw [e, neg_smul, sub_neg_eq_add]
  refine ⟨(1 + ρ * w⁻¹ ^ p)⁻¹ • ∑ n ∈ Finset.range p, (w⁻¹ ^ (n + 1)) • T ^ n, ?_, ?_, ?_⟩
  · rw [mul_smul_comm, resolvent_telescope_left T w hw p, hkey, smul_smul,
      inv_mul_cancel₀ hd0, one_smul]
  · rw [smul_mul_assoc, resolvent_telescope_right T w hw p, hkey, smul_smul,
      inv_mul_cancel₀ hd0, one_smul]
  · have hGle : ‖∑ n ∈ Finset.range p, (w⁻¹ ^ (n + 1)) • T ^ n‖
        ≤ ∑ n ∈ Finset.range p, ‖w‖⁻¹ ^ (n + 1) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_smul, norm_pow w⁻¹ (n + 1), norm_inv w]
      have h0 : 0 ≤ ‖w‖⁻¹ ^ (n + 1) := by positivity
      calc ‖w‖⁻¹ ^ (n + 1) * ‖T ^ n‖ ≤ ‖w‖⁻¹ ^ (n + 1) * 1 :=
            mul_le_mul_of_nonneg_left (hT n) h0
        _ = ‖w‖⁻¹ ^ (n + 1) := mul_one _
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range p, ‖w‖⁻¹ ^ (n + 1) :=
      Finset.sum_nonneg fun n _ => by positivity
    have hinv : ‖1 + ρ * w⁻¹ ^ p‖⁻¹ ≤ (1 - ‖ρ‖ * ‖w‖⁻¹ ^ p)⁻¹ := inv_anti₀ hpos hdn
    rw [norm_smul, norm_inv (1 + ρ * w⁻¹ ^ p), div_eq_inv_mul]
    calc ‖1 + ρ * w⁻¹ ^ p‖⁻¹ * ‖∑ n ∈ Finset.range p, (w⁻¹ ^ (n + 1)) • T ^ n‖
        ≤ ‖1 + ρ * w⁻¹ ^ p‖⁻¹ * ∑ n ∈ Finset.range p, ‖w‖⁻¹ ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hGle (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ (1 - ‖ρ‖ * ‖w‖⁻¹ ^ p)⁻¹ * ∑ n ∈ Finset.range p, ‖w‖⁻¹ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hinv hsum0

/-- **Neumann step.**  If `S` is a two-sided inverse of `a` and `‖(a - b) S‖ ≤ 1/2`, then `b`
has a two-sided inverse `X` with `‖X‖ ≤ 2 ‖S‖`. -/
theorem inverse_perturb [HasSummableGeomSeries R] (a b S : R) (haS : a * S = 1)
    (hSa : S * a = 1) (ht : ‖(a - b) * S‖ ≤ 1 / 2) :
    ∃ X : R, b * X = 1 ∧ X * b = 1 ∧ ‖X‖ ≤ 2 * ‖S‖ := by
  have ht1 : ‖(a - b) * S‖ < 1 := by linarith
  obtain ⟨u, hu⟩ : IsUnit (1 - (a - b) * S) := isUnit_one_sub_of_norm_lt_one ht1
  have hb : b = (u : R) * a := by
    rw [hu]
    calc b = a - (a - b) * (S * a) := by rw [hSa, mul_one]; abel
      _ = (1 - (a - b) * S) * a := by noncomm_ring
  refine ⟨S * (↑u⁻¹ : R), ?_, ?_, ?_⟩
  · rw [hb, mul_assoc, ← mul_assoc a S, haS, one_mul, Units.mul_inv]
  · rw [hb, ← mul_assoc, mul_assoc S, Units.inv_mul, mul_one, hSa]
  · have hXu : S * (↑u⁻¹ : R) * (u : R) = S := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hu, mul_sub, mul_one] at hXu
    have hX : S * (↑u⁻¹ : R) = S + S * (↑u⁻¹ : R) * ((a - b) * S) := by
      calc S * (↑u⁻¹ : R)
          = (S * (↑u⁻¹ : R) - S * (↑u⁻¹ : R) * ((a - b) * S))
              + S * (↑u⁻¹ : R) * ((a - b) * S) := by abel
        _ = S + S * (↑u⁻¹ : R) * ((a - b) * S) := by rw [hXu]
    have h1 : ‖S * (↑u⁻¹ : R)‖ ≤ ‖S‖ + ‖S * (↑u⁻¹ : R)‖ * ‖(a - b) * S‖ := by
      calc ‖S * (↑u⁻¹ : R)‖ = ‖S + S * (↑u⁻¹ : R) * ((a - b) * S)‖ := by rw [← hX]
        _ ≤ ‖S‖ + ‖S * (↑u⁻¹ : R) * ((a - b) * S)‖ := norm_add_le _ _
        _ ≤ ‖S‖ + ‖S * (↑u⁻¹ : R)‖ * ‖(a - b) * S‖ := by
            linarith [norm_mul_le (S * (↑u⁻¹ : R)) ((a - b) * S)]
    have h2 : ‖S * (↑u⁻¹ : R)‖ * ‖(a - b) * S‖ ≤ ‖S * (↑u⁻¹ : R)‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    linarith

/-- **Steps 2–3 of Proposition 5.24 (abstract form).**  Let `A ^ p = -ρ • 1`, `‖A ^ n‖ ≤ 1`,
`|ρ| |w|^{-p} < 1`, let `Q` bound the explicit resolvent norm of `cyclic_resolvent`, and let
`‖B - A‖ Q ≤ 1/2`.  Then `w • 1 - B` has a two-sided inverse of norm at most `2 Q`. -/
theorem cyclic_perturb_resolvent [NormedAlgebra ℂ R] [HasSummableGeomSeries R] (A B : R)
    (p : ℕ) (ρ w : ℂ) (hw : w ≠ 0) (hAp : A ^ p = (-ρ) • (1 : R)) (hA : ∀ n, ‖A ^ n‖ ≤ 1)
    (hd : ‖ρ‖ * ‖w‖⁻¹ ^ p < 1) (Q : ℝ)
    (hQ : (∑ n ∈ Finset.range p, ‖w‖⁻¹ ^ (n + 1)) / (1 - ‖ρ‖ * ‖w‖⁻¹ ^ p) ≤ Q)
    (hBA : ‖B - A‖ * Q ≤ 1 / 2) :
    ∃ X : R, (w • (1 : R) - B) * X = 1 ∧ X * (w • (1 : R) - B) = 1 ∧ ‖X‖ ≤ 2 * Q := by
  obtain ⟨S, hS1, hS2, hS3⟩ := cyclic_resolvent A p ρ w hw hAp hA hd
  have hSQ : ‖S‖ ≤ Q := hS3.trans hQ
  have hab : (w • (1 : R) - A) - (w • (1 : R) - B) = B - A := by abel
  have ht : ‖((w • (1 : R) - A) - (w • (1 : R) - B)) * S‖ ≤ 1 / 2 := by
    rw [hab]
    calc ‖(B - A) * S‖ ≤ ‖B - A‖ * ‖S‖ := norm_mul_le _ _
      _ ≤ ‖B - A‖ * Q := mul_le_mul_of_nonneg_left hSQ (norm_nonneg _)
      _ ≤ 1 / 2 := hBA
  obtain ⟨X, hX1, hX2, hX3⟩ := inverse_perturb _ _ S hS1 hS2 ht
  exact ⟨X, hX1, hX2, by linarith⟩

/-- Hypothesis check for `cyclic_perturb_resolvent` (`R = ℂ`, `A = B = 0`, `p = 1`, `ρ = 0`,
`w = 1`, `Q = 1`): the hypotheses are satisfiable, so the statement is not vacuous. -/
theorem cyclic_perturb_example :
    ∃ X : ℂ, ((1 : ℂ) • (1 : ℂ) - 0) * X = 1 ∧ X * ((1 : ℂ) • (1 : ℂ) - 0) = 1 ∧
      ‖X‖ ≤ 2 * 1 :=
  cyclic_perturb_resolvent (0 : ℂ) 0 1 0 1 one_ne_zero (by norm_num)
    (by intro n; cases n <;> simp) (by norm_num) 1 (by norm_num) (by norm_num)

end UnitCourant
