import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Abstract perturbation core of Theorem 5.4 (C11)

Theorem 5.4 of the paper compares the one-step map `B = A_λ` of the leapfrog scheme at Courant
number `λ < 1` with the exact map `A = A_1` at Courant number one, in the operator norm induced
by the discrete energy.  Steps (iii)–(iv) of its proof only use

* `‖A‖ ≤ 1` (dissipation, Theorem 3.2),
* `‖A ^ p‖ ≤ r` with `p = 2N` (the `2N`-step identity, Theorem 3.3, gives `r = |ρ|`),
* `‖B - A‖ ≤ κ` (step (ii) of the proof, `κ = K (1 - λ) N`, paper only),
* `(1 + κ) ^ p - 1 ≤ (1 - r) / 2` (the smallness condition `(1 - λ) N² ≤ β₀`).

Here these steps are proved in an arbitrary normed ring with `‖1‖ = 1` (for instance the
continuous linear endomorphisms of a nontrivial normed space).  The concrete estimates of steps
(i)–(ii) are not formalised; they enter only through the hypothesis `‖B - A‖ ≤ κ`.
-/

namespace UnitCourant

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- Step (iii): `‖B ^ m - A ^ m‖ ≤ (1 + κ) ^ m - 1` and `‖B ^ m‖ ≤ (1 + κ) ^ m`
when `‖A‖ ≤ 1` and `‖B - A‖ ≤ κ`. -/
theorem norm_pow_sub_pow_le {A B : R} {κ : ℝ} (hκ : 0 ≤ κ) (hA : ‖A‖ ≤ 1)
    (hBA : ‖B - A‖ ≤ κ) (m : ℕ) :
    ‖B ^ m - A ^ m‖ ≤ (1 + κ) ^ m - 1 ∧ ‖B ^ m‖ ≤ (1 + κ) ^ m ∧ ‖A ^ m‖ ≤ 1 := by
  have hB : ‖B‖ ≤ 1 + κ := by
    calc ‖B‖ = ‖(B - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ 1 + κ := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h1' : 0 ≤ (1 + κ) ^ m - 1 := le_trans (norm_nonneg _) h1
    have hκ1 : (0 : ℝ) ≤ 1 + κ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hsplit : B ^ (m + 1) - A ^ (m + 1) = (B ^ m - A ^ m) * B + A ^ m * (B - A) := by
        rw [pow_succ, pow_succ, sub_mul, mul_sub]
        abel
      calc ‖B ^ (m + 1) - A ^ (m + 1)‖
          = ‖(B ^ m - A ^ m) * B + A ^ m * (B - A)‖ := by rw [hsplit]
        _ ≤ ‖(B ^ m - A ^ m) * B‖ + ‖A ^ m * (B - A)‖ := norm_add_le _ _
        _ ≤ ‖B ^ m - A ^ m‖ * ‖B‖ + ‖A ^ m‖ * ‖B - A‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ((1 + κ) ^ m - 1) * (1 + κ) + 1 * κ :=
            add_le_add (mul_le_mul h1 hB (norm_nonneg _) h1')
              (mul_le_mul h3 hBA (norm_nonneg _) zero_le_one)
        _ = (1 + κ) ^ (m + 1) - 1 := by ring
    · calc ‖B ^ (m + 1)‖ = ‖B ^ m * B‖ := by rw [pow_succ]
        _ ≤ ‖B ^ m‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ (1 + κ) ^ m * (1 + κ) := mul_le_mul h2 hB (norm_nonneg _) (pow_nonneg hκ1 m)
        _ = (1 + κ) ^ (m + 1) := (pow_succ (1 + κ) m).symm
    · calc ‖A ^ (m + 1)‖ = ‖A ^ m * A‖ := by rw [pow_succ]
        _ ≤ ‖A ^ m‖ * ‖A‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul h3 hA (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- Steps (iii)–(iv): if moreover `‖A ^ p‖ ≤ r` and `(1 + κ) ^ p - 1 ≤ (1 - r) / 2`, then
`‖B ^ n‖ ≤ q ^ ⌊n / p⌋ (1 + κ) ^ (n mod p)` with `q = (1 + r) / 2`. -/
theorem norm_pow_le_of_perturb {A B : R} {κ r : ℝ} {p : ℕ} (hκ : 0 ≤ κ) (hA : ‖A‖ ≤ 1)
    (hBA : ‖B - A‖ ≤ κ) (hAp : ‖A ^ p‖ ≤ r) (hsmall : (1 + κ) ^ p - 1 ≤ (1 - r) / 2)
    (n : ℕ) : ‖B ^ n‖ ≤ ((1 + r) / 2) ^ (n / p) * (1 + κ) ^ (n % p) := by
  have hq : ‖B ^ p‖ ≤ (1 + r) / 2 := by
    calc ‖B ^ p‖ = ‖(B ^ p - A ^ p) + A ^ p‖ := by rw [sub_add_cancel]
      _ ≤ ‖B ^ p - A ^ p‖ + ‖A ^ p‖ := norm_add_le _ _
      _ ≤ ((1 + κ) ^ p - 1) + r := add_le_add (norm_pow_sub_pow_le hκ hA hBA p).1 hAp
      _ ≤ (1 + r) / 2 := by linarith
  have hq0 : 0 ≤ (1 + r) / 2 := le_trans (norm_nonneg _) hq
  have hpow : ∀ k : ℕ, ‖(B ^ p) ^ k‖ ≤ ((1 + r) / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(B ^ p) ^ (k + 1)‖ = ‖(B ^ p) ^ k * B ^ p‖ := by rw [pow_succ]
        _ ≤ ‖(B ^ p) ^ k‖ * ‖B ^ p‖ := norm_mul_le _ _
        _ ≤ ((1 + r) / 2) ^ k * ((1 + r) / 2) :=
            mul_le_mul ih hq (norm_nonneg _) (pow_nonneg hq0 k)
        _ = ((1 + r) / 2) ^ (k + 1) := (pow_succ _ k).symm
  have hn : B ^ n = (B ^ p) ^ (n / p) * B ^ (n % p) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hn]
  calc ‖(B ^ p) ^ (n / p) * B ^ (n % p)‖ ≤ ‖(B ^ p) ^ (n / p)‖ * ‖B ^ (n % p)‖ :=
        norm_mul_le _ _
    _ ≤ ((1 + r) / 2) ^ (n / p) * (1 + κ) ^ (n % p) :=
        mul_le_mul (hpow _) (norm_pow_sub_pow_le hκ hA hBA (n % p)).2.1 (norm_nonneg _)
          (pow_nonneg hq0 _)

/-- The hypotheses of `norm_pow_le_of_perturb` are satisfiable with `B ≠ A`
(in `ℝ`: `A = 1/2`, `B = 3/5`, `κ = 1/10`, `p = 1`, `r = 1/2`). -/
example : ∀ n : ℕ, ‖((3 : ℝ) / 5) ^ n‖ ≤ ((1 + 1 / 2) / 2) ^ (n / 1) * (1 + 1 / 10) ^ (n % 1) :=
  norm_pow_le_of_perturb (A := (1 : ℝ) / 2) (by norm_num)
    (by rw [Real.norm_eq_abs, abs_le]; constructor <;> norm_num)
    (by rw [Real.norm_eq_abs, abs_le]; constructor <;> norm_num)
    (by rw [pow_one, Real.norm_eq_abs, abs_le]; constructor <;> norm_num)
    (by norm_num)

/-- Sharp form of steps (iii)–(iv) (used for Corollary 5.25, C22): without any smallness
assumption, `‖B ^ p‖ ≤ q := r + ((1 + κ) ^ p - 1)` and
`‖B ^ n‖ ≤ q ^ ⌊n / p⌋ (1 + κ) ^ (n mod p)`; this gives decay when `q < 1`. -/
theorem norm_pow_le_of_perturb_sharp {A B : R} {κ r : ℝ} {p : ℕ} (hκ : 0 ≤ κ) (hA : ‖A‖ ≤ 1)
    (hBA : ‖B - A‖ ≤ κ) (hAp : ‖A ^ p‖ ≤ r) (n : ℕ) :
    ‖B ^ n‖ ≤ (r + ((1 + κ) ^ p - 1)) ^ (n / p) * (1 + κ) ^ (n % p) := by
  have hq : ‖B ^ p‖ ≤ r + ((1 + κ) ^ p - 1) := by
    calc ‖B ^ p‖ = ‖(B ^ p - A ^ p) + A ^ p‖ := by rw [sub_add_cancel]
      _ ≤ ‖B ^ p - A ^ p‖ + ‖A ^ p‖ := norm_add_le _ _
      _ ≤ ((1 + κ) ^ p - 1) + r := add_le_add (norm_pow_sub_pow_le hκ hA hBA p).1 hAp
      _ = r + ((1 + κ) ^ p - 1) := add_comm _ _
  have hq0 : 0 ≤ r + ((1 + κ) ^ p - 1) := le_trans (norm_nonneg _) hq
  have hpow : ∀ k : ℕ, ‖(B ^ p) ^ k‖ ≤ (r + ((1 + κ) ^ p - 1)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(B ^ p) ^ (k + 1)‖ = ‖(B ^ p) ^ k * B ^ p‖ := by rw [pow_succ]
        _ ≤ ‖(B ^ p) ^ k‖ * ‖B ^ p‖ := norm_mul_le _ _
        _ ≤ (r + ((1 + κ) ^ p - 1)) ^ k * (r + ((1 + κ) ^ p - 1)) :=
            mul_le_mul ih hq (norm_nonneg _) (pow_nonneg hq0 k)
        _ = (r + ((1 + κ) ^ p - 1)) ^ (k + 1) := (pow_succ _ k).symm
  have hn : B ^ n = (B ^ p) ^ (n / p) * B ^ (n % p) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hn]
  calc ‖(B ^ p) ^ (n / p) * B ^ (n % p)‖ ≤ ‖(B ^ p) ^ (n / p)‖ * ‖B ^ (n % p)‖ :=
        norm_mul_le _ _
    _ ≤ (r + ((1 + κ) ^ p - 1)) ^ (n / p) * (1 + κ) ^ (n % p) :=
        mul_le_mul (hpow _) (norm_pow_sub_pow_le hκ hA hBA (n % p)).2.1 (norm_nonneg _)
          (pow_nonneg hq0 _)

/-- The hypotheses of `norm_pow_le_of_perturb_sharp` are satisfiable with `B ≠ A`
(in `ℝ`: `A = 1/2`, `B = 3/5`, `κ = 1/10`, `p = 1`, `r = 1/2`, so `q = 3/5`). -/
theorem norm_pow_le_of_perturb_sharp_example :
    ∀ n : ℕ, ‖((3 : ℝ) / 5) ^ n‖ ≤ (1 / 2 + ((1 + 1 / 10) ^ 1 - 1)) ^ (n / 1)
      * (1 + 1 / 10) ^ (n % 1) :=
  norm_pow_le_of_perturb_sharp (A := (1 : ℝ) / 2) (by norm_num)
    (by rw [Real.norm_eq_abs, abs_le]; constructor <;> norm_num)
    (by rw [Real.norm_eq_abs, abs_le]; constructor <;> norm_num)
    (by rw [pow_one, Real.norm_eq_abs, abs_le]; constructor <;> norm_num)

end UnitCourant
