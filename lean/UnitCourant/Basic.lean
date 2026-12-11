import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.LinearCombination

/-!
# The leapfrog scheme at Courant number one for the boundary-damped string

Grid points `j = 0, 1, …, M + 1` (so `N = M + 1` cells, `h = 1 / N`), time levels
`n = 0, 1, 2, …` with `Δt = h` (Courant number one).  A grid function in space-time is
`u : ℕ → ℕ → ℝ`, `u n j ≈ u(n Δt, j h)`.  Values of `u n j` for `j > M + 1` are never used.

The scheme (see `IsSolution`):
* interior points `1 ≤ j ≤ M`: `u^{n+1}_j = u^n_{j+1} + u^n_{j-1} - u^{n-1}_j`
  (centred leapfrog scheme with `(Δt/h)^2 = 1`);
* left end:  `u^{n+1}_0     = (1 + ρ₀) u^n_1 - ρ₀ u^{n-1}_0`;
* right end: `u^{n+1}_{M+1} = (1 + ρ₁) u^n_M - ρ₁ u^{n-1}_{M+1}`.

For the damping condition `u_x + k u_t = 0` discretised with a centred ghost point one gets
the boundary rule with `ρ = (1 - k)/(1 + k)` (`ghost_closure`); Dirichlet is `ρ = -1` with
compatible data (`left_zero`).

Characteristic variables `a n j = u^{n+1}_{j+1} - u^n_j`, `b n j = u^{n+1}_j - u^n_{j+1}`
(`0 ≤ j ≤ M`) are transported exactly and reflected with factors `ρ₀`, `ρ₁`; the energy
`energy M u n = ∑_{j ≤ M} (a² + b²)/2` satisfies an exact dissipation identity
(`energy_succ`) and the exact `2N`-step identity `energy (n + 2N) = (ρ₀ ρ₁)^2 energy n`
(`energy_period`).
-/

namespace UnitCourant

open Finset

/-- `u` solves the leapfrog scheme at Courant number one on the grid `0, …, M + 1`
with boundary reflection parameters `ρ₀` (at `j = 0`) and `ρ₁` (at `j = M + 1`).
Time levels are written `n`, `n + 1`, `n + 1 + 1`; interior points are `j + 1` with `j < M`. -/
structure IsSolution (M : ℕ) (ρ₀ ρ₁ : ℝ) (u : ℕ → ℕ → ℝ) : Prop where
  interior : ∀ n j, j < M →
    u (n + 1 + 1) (j + 1) = u (n + 1) (j + 1 + 1) + u (n + 1) j - u n (j + 1)
  left : ∀ n, u (n + 1 + 1) 0 = (1 + ρ₀) * u (n + 1) 1 - ρ₀ * u n 0
  right : ∀ n, u (n + 1 + 1) (M + 1) = (1 + ρ₁) * u (n + 1) M - ρ₁ * u n (M + 1)

/-- Characteristic difference `≈ h (u_t + u_x)`, transported to the left (`a_shift`). -/
noncomputable def a (u : ℕ → ℕ → ℝ) (n j : ℕ) : ℝ := u (n + 1) (j + 1) - u n j

/-- Characteristic difference `≈ h (u_t - u_x)`, transported to the right (`b_shift`). -/
noncomputable def b (u : ℕ → ℕ → ℝ) (n j : ℕ) : ℝ := u (n + 1) j - u n (j + 1)

/-- Discrete (cell-centred) energy at time level `n + 1/2`. -/
noncomputable def energy (M : ℕ) (u : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (M + 1), ((a u n j) ^ 2 + (b u n j) ^ 2) / 2

/-- The characteristic energy density is the midpoint energy density:
`a² + b² = ((Y_j + Y_{j+1})² + (Z_{j+1} - Z_j)²)/2` with `Y = u^{n+1} - u^n`,
`Z = u^{n+1} + u^n`. -/
theorem density_eq (u : ℕ → ℕ → ℝ) (n j : ℕ) :
    (a u n j) ^ 2 + (b u n j) ^ 2 =
      (((u (n + 1) j - u n j) + (u (n + 1) (j + 1) - u n (j + 1))) ^ 2 +
        ((u (n + 1) (j + 1) + u n (j + 1)) - (u (n + 1) j + u n j)) ^ 2) / 2 := by
  simp only [a, b]
  ring

/-- Centred ghost-point closure of `u_x + k u_t = 0` at Courant number one:
`(1 + k) x = 2 y - (1 - k) z` is the boundary rule with `ρ (1 + k) = 1 - k`. -/
theorem ghost_closure {k ρ x y z : ℝ} (hk : 0 ≤ k) (hρ : ρ * (1 + k) = 1 - k)
    (h : (1 + k) * x = 2 * y - (1 - k) * z) : x = (1 + ρ) * y - ρ * z := by
  have hk1 : (1 + k) ≠ 0 := (by linarith : (0 : ℝ) < 1 + k).ne'
  apply mul_left_cancel₀ hk1
  linear_combination h + (z - y) * hρ

section Transport

variable {M : ℕ} {ρ₀ ρ₁ : ℝ} {u : ℕ → ℕ → ℝ}

theorem a_shift (hu : IsSolution M ρ₀ ρ₁ u) (n j : ℕ) (hj : j < M) :
    a u (n + 1) j = a u n (j + 1) := by
  simp only [a]
  rw [hu.interior n j hj]
  ring

theorem b_shift (hu : IsSolution M ρ₀ ρ₁ u) (n j : ℕ) (hj : j < M) :
    b u (n + 1) (j + 1) = b u n j := by
  simp only [b]
  rw [hu.interior n j hj]
  ring

theorem a_right (hu : IsSolution M ρ₀ ρ₁ u) (n : ℕ) :
    a u (n + 1) M = ρ₁ * b u n M := by
  simp only [a, b]
  rw [hu.right n]
  ring

theorem b_left (hu : IsSolution M ρ₀ ρ₁ u) (n : ℕ) :
    b u (n + 1) 0 = ρ₀ * a u n 0 := by
  simp only [a, b, zero_add]
  rw [hu.left n]
  ring

theorem a_shift_iter (hu : IsSolution M ρ₀ ρ₁ u) :
    ∀ m n j, j + m ≤ M → a u (n + m) j = a u n (j + m) := by
  intro m
  induction m with
  | zero => intro n j _; simp
  | succ m ih =>
    intro n j hj
    rw [show n + (m + 1) = n + m + 1 by omega, a_shift hu (n + m) j (by omega),
      ih n (j + 1) (by omega), show j + 1 + m = j + (m + 1) by omega]

theorem b_shift_iter (hu : IsSolution M ρ₀ ρ₁ u) :
    ∀ m n j, j + m ≤ M → b u (n + m) (j + m) = b u n j := by
  intro m
  induction m with
  | zero => intro n j _; simp
  | succ m ih =>
    intro n j hj
    rw [show n + (m + 1) = n + m + 1 by omega, show j + (m + 1) = j + m + 1 by omega,
      b_shift hu (n + m) (j + m) (by omega), ih n j (by omega)]

/-- After `2N = 2 (M + 1)` steps every right-going characteristic value has been reflected
once at each end. -/
theorem a_period (hu : IsSolution M ρ₀ ρ₁ u) (n j : ℕ) (hj : j ≤ M) :
    a u (n + 2 * (M + 1)) j = ρ₀ * ρ₁ * a u n j := by
  have h1 := a_shift_iter hu (M - j) (n + M + j + 2) j (by omega)
  have h2 := a_right hu (n + M + j + 1)
  have h3 := b_shift_iter hu M (n + j + 1) 0 (by omega)
  have h4 := b_left hu (n + j)
  have h5 := a_shift_iter hu j n 0 (by omega)
  rw [zero_add] at h3 h5
  rw [show n + 2 * (M + 1) = n + M + j + 2 + (M - j) by omega, h1,
    show j + (M - j) = M by omega, show n + M + j + 2 = n + M + j + 1 + 1 by omega, h2,
    show n + M + j + 1 = n + j + 1 + M by omega, h3, h4, h5]
  ring

theorem b_period (hu : IsSolution M ρ₀ ρ₁ u) (n j : ℕ) (hj : j ≤ M) :
    b u (n + 2 * (M + 1)) j = ρ₀ * ρ₁ * b u n j := by
  have h1 := b_shift_iter hu j (n + 2 * M + 2 - j) 0 (by omega)
  have h2 := b_left hu (n + 2 * M + 1 - j)
  have h3 := a_shift_iter hu M (n + M + 1 - j) 0 (by omega)
  have h4 := a_right hu (n + M - j)
  have h5 := b_shift_iter hu (M - j) n j (by omega)
  rw [zero_add] at h1 h3
  rw [show j + (M - j) = M by omega] at h5
  rw [show n + 2 * (M + 1) = n + 2 * M + 2 - j + j by omega, h1,
    show n + 2 * M + 2 - j = n + 2 * M + 1 - j + 1 by omega, h2,
    show n + 2 * M + 1 - j = n + M + 1 - j + M by omega, h3,
    show n + M + 1 - j = n + M - j + 1 by omega, h4,
    show n + M - j = n + (M - j) by omega, h5]
  ring

end Transport

section Energy

variable {M : ℕ} {ρ₀ ρ₁ : ℝ} {u : ℕ → ℕ → ℝ}

theorem energy_eq (n : ℕ) :
    energy M u n =
      ((∑ j ∈ range (M + 1), (a u n j) ^ 2) + ∑ j ∈ range (M + 1), (b u n j) ^ 2) / 2 := by
  unfold energy
  rw [← sum_add_distrib]
  simp only [div_eq_mul_inv]
  rw [sum_mul]

/-- **C2. Exact dissipation identity.** -/
theorem energy_succ (hu : IsSolution M ρ₀ ρ₁ u) (n : ℕ) :
    energy M u (n + 1) =
      energy M u n - (1 - ρ₁ ^ 2) / 2 * (b u n M) ^ 2 - (1 - ρ₀ ^ 2) / 2 * (a u n 0) ^ 2 := by
  have hA1 : ∑ j ∈ range (M + 1), (a u (n + 1) j) ^ 2 =
      ∑ j ∈ range M, (a u n (j + 1)) ^ 2 + ρ₁ ^ 2 * (b u n M) ^ 2 := by
    rw [sum_range_succ, a_right hu n]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [a_shift hu n j (mem_range.mp hj)]
    · ring
  have hB1 : ∑ j ∈ range (M + 1), (b u (n + 1) j) ^ 2 =
      ∑ j ∈ range M, (b u n j) ^ 2 + ρ₀ ^ 2 * (a u n 0) ^ 2 := by
    rw [sum_range_succ', b_left hu n]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [b_shift hu n j (mem_range.mp hj)]
    · ring
  have hA0 : ∑ j ∈ range (M + 1), (a u n j) ^ 2 =
      ∑ j ∈ range M, (a u n (j + 1)) ^ 2 + (a u n 0) ^ 2 := by
    rw [sum_range_succ']
  have hB0 : ∑ j ∈ range (M + 1), (b u n j) ^ 2 =
      ∑ j ∈ range M, (b u n j) ^ 2 + (b u n M) ^ 2 := by
    rw [sum_range_succ]
  rw [energy_eq, energy_eq, hA1, hB1, hA0, hB0]
  ring

theorem sq_le_one_of_abs {ρ : ℝ} (h : |ρ| ≤ 1) : ρ ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  nlinarith

/-- **C2'. Monotonicity** for `|ρ₀|, |ρ₁| ≤ 1`. -/
theorem energy_succ_le (hu : IsSolution M ρ₀ ρ₁ u) (h₀ : |ρ₀| ≤ 1) (h₁ : |ρ₁| ≤ 1)
    (n : ℕ) : energy M u (n + 1) ≤ energy M u n := by
  rw [energy_succ hu n]
  have e₀ := sq_le_one_of_abs h₀
  have e₁ := sq_le_one_of_abs h₁
  have k₁ : 0 ≤ (1 - ρ₁ ^ 2) / 2 * (b u n M) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have k₀ : 0 ≤ (1 - ρ₀ ^ 2) / 2 * (a u n 0) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem energy_le_of_le (hu : IsSolution M ρ₀ ρ₁ u) (h₀ : |ρ₀| ≤ 1) (h₁ : |ρ₁| ≤ 1)
    (k : ℕ) : ∀ m, energy M u (k + m) ≤ energy M u k := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = k + m + 1 by omega]
    exact le_trans (energy_succ_le hu h₀ h₁ (k + m)) ih

/-- **C3. Exact `2N`-step identity.** -/
theorem energy_period (hu : IsSolution M ρ₀ ρ₁ u) (n : ℕ) :
    energy M u (n + 2 * (M + 1)) = (ρ₀ * ρ₁) ^ 2 * energy M u n := by
  unfold energy
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [a_period hu n j (by omega), b_period hu n j (by omega)]
  ring

theorem energy_iter_period (hu : IsSolution M ρ₀ ρ₁ u) (r : ℕ) :
    ∀ q : ℕ, energy M u (r + 2 * (M + 1) * q) = ((ρ₀ * ρ₁) ^ 2) ^ q * energy M u r := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 2 * (M + 1) * (q + 1) = r + 2 * (M + 1) * q + 2 * (M + 1) by ring,
      energy_period hu, ih]
    ring

/-- **C4. Uniform exponential decay** with the exact rate:
`E^n ≤ ((ρ₀ρ₁)²)^⌊n / 2N⌋ E^0`, `N = M + 1`. -/
theorem energy_decay (hu : IsSolution M ρ₀ ρ₁ u) (h₀ : |ρ₀| ≤ 1) (h₁ : |ρ₁| ≤ 1) (n : ℕ) :
    energy M u n ≤ ((ρ₀ * ρ₁) ^ 2) ^ (n / (2 * (M + 1))) * energy M u 0 := by
  have hmono : energy M u (n % (2 * (M + 1))) ≤ energy M u 0 := by
    simpa using energy_le_of_le hu h₀ h₁ 0 (n % (2 * (M + 1)))
  calc energy M u n
      = energy M u (n % (2 * (M + 1)) + 2 * (M + 1) * (n / (2 * (M + 1)))) := by
        rw [Nat.mod_add_div]
    _ = ((ρ₀ * ρ₁) ^ 2) ^ (n / (2 * (M + 1))) * energy M u (n % (2 * (M + 1))) :=
        energy_iter_period hu _ _
    _ ≤ ((ρ₀ * ρ₁) ^ 2) ^ (n / (2 * (M + 1))) * energy M u 0 :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- The rate in C4 is attained: equality holds along the subsequence `n = 2Nq`. -/
theorem energy_decay_sharp (hu : IsSolution M ρ₀ ρ₁ u) (q : ℕ) :
    energy M u (2 * (M + 1) * q) = ((ρ₀ * ρ₁) ^ 2) ^ q * energy M u 0 := by
  simpa using energy_iter_period hu 0 q

/-- **C5(a).** If one end is transparent (`ρ₀ ρ₁ = 0`) the energy vanishes after `2N` steps. -/
theorem energy_extinct (hu : IsSolution M ρ₀ ρ₁ u) (h : ρ₀ * ρ₁ = 0) (n : ℕ)
    (hn : 2 * (M + 1) ≤ n) : energy M u n = 0 := by
  have e : n = (n - 2 * (M + 1)) + 2 * (M + 1) := by omega
  rw [e, energy_period hu, h]
  simp

theorem zero_of_energy_zero {n : ℕ} (hE : energy M u n = 0) (h0 : u n 0 = 0)
    (h1 : u (n + 1) 0 = 0) : ∀ j, j ≤ M + 1 → u n j = 0 ∧ u (n + 1) j = 0 := by
  have hab : ∀ j ∈ range (M + 1), a u n j = 0 ∧ b u n j = 0 := by
    have hnn : ∀ j ∈ range (M + 1), 0 ≤ ((a u n j) ^ 2 + (b u n j) ^ 2) / 2 :=
      fun j _ => by positivity
    have hE' : ∑ j ∈ range (M + 1), ((a u n j) ^ 2 + (b u n j) ^ 2) / 2 = 0 := hE
    have hz := (sum_eq_zero_iff_of_nonneg hnn).mp hE'
    intro j hj
    have h := hz j hj
    have ha : (a u n j) ^ 2 = 0 := by nlinarith [sq_nonneg (a u n j), sq_nonneg (b u n j)]
    have hb : (b u n j) ^ 2 = 0 := by nlinarith [sq_nonneg (a u n j), sq_nonneg (b u n j)]
    exact ⟨(pow_eq_zero_iff two_ne_zero).mp ha, (pow_eq_zero_iff two_ne_zero).mp hb⟩
  intro j
  induction j with
  | zero => intro _; exact ⟨h0, h1⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    obtain ⟨ha, hb⟩ := hab j (mem_range.mpr (by omega))
    simp only [a, b] at ha hb
    constructor <;> linarith

/-- Dirichlet end: with `ρ₀ = -1` and compatible data the left boundary value stays `0`. -/
theorem left_zero (hu : IsSolution M (-1) ρ₁ u) (h0 : u 0 0 = 0) (h1 : u 1 0 = 0) :
    ∀ n, u n 0 = 0 ∧ u (n + 1) 0 = 0 := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hu.left n, ih.1]
    ring

/-- With Dirichlet data at `j = 0`, `E^n = 0` forces `u^n = u^{n+1} = 0`:
the energy is a norm on Dirichlet-compatible states. -/
theorem state_zero_of_energy_zero (hu : IsSolution M (-1) ρ₁ u) (h0 : u 0 0 = 0)
    (h1 : u 1 0 = 0) {n : ℕ} (hE : energy M u n = 0) :
    ∀ j, j ≤ M + 1 → u n j = 0 ∧ u (n + 1) j = 0 :=
  zero_of_energy_zero hE (left_zero hu h0 h1 n).1 (left_zero hu h0 h1 n).2

/-- **C5(b). Exact extinction.** Dirichlet at `x = 0`, transparent damping (`k = 1`, i.e.
`ρ₁ = 0`) at `x = 1`: the discrete solution vanishes identically from time level `2N` on. -/
theorem extinction (hu : IsSolution M (-1) 0 u) (h0 : u 0 0 = 0) (h1 : u 1 0 = 0)
    (n : ℕ) (hn : 2 * (M + 1) ≤ n) : ∀ j, j ≤ M + 1 → u n j = 0 := by
  intro j hj
  have hE : energy M u n = 0 := energy_extinct hu (by norm_num) n hn
  exact (state_zero_of_energy_zero hu h0 h1 hE j hj).1

/-- **C5(c), exact value one step before extinction.** Dirichlet at `x = 0`, `ρ₁ = 0`:
`u^{2N-1}_N = u^1_N - u^0_{N-1}` (= `a^0_{N-1}`), with `N = M + 1`. -/
theorem extinction_last (hu : IsSolution M (-1) 0 u) (h0 : u 0 0 = 0) (h1 : u 1 0 = 0) :
    u (2 * M + 1) (M + 1) = u 1 (M + 1) - u 0 M := by
  have e1 : a u M 0 = a u 0 M := by simpa using a_shift_iter hu M 0 0 (by omega)
  have e2 : b u (M + 1) 0 = -a u M 0 := by rw [b_left hu M]; ring
  have e3 : b u (2 * M + 1) M = b u (M + 1) 0 := by
    have h := b_shift_iter hu M (M + 1) 0 (by omega)
    rw [show M + 1 + M = 2 * M + 1 by omega, zero_add] at h
    exact h
  have e4 : u (2 * M + 1 + 1) M = 0 :=
    extinction hu h0 h1 (2 * M + 1 + 1) (by omega) M (by omega)
  have key : b u (2 * M + 1) M = -a u 0 M := by rw [e3, e2, e1]
  have hb : b u (2 * M + 1) M = u (2 * M + 1 + 1) M - u (2 * M + 1) (M + 1) := rfl
  have ha : a u 0 M = u 1 (M + 1) - u 0 M := rfl
  rw [hb, ha, e4] at key
  linarith

end Energy

section Existence

/-- One step of the scheme: from levels `p = u^{n-1}`, `q = u^n` to `u^{n+1}`. -/
noncomputable def next (M : ℕ) (ρ₀ ρ₁ : ℝ) (p q : ℕ → ℝ) : ℕ → ℝ := fun j =>
  if j = 0 then (1 + ρ₀) * q 1 - ρ₀ * p 0
  else if j = M + 1 then (1 + ρ₁) * q M - ρ₁ * p (M + 1)
  else q (j + 1) + q (j - 1) - p j

/-- Pairs of consecutive time levels. -/
noncomputable def pairs (M : ℕ) (ρ₀ ρ₁ : ℝ) (f g : ℕ → ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (f, g)
  | n + 1 => ((pairs M ρ₀ ρ₁ f g n).2, next M ρ₀ ρ₁ (pairs M ρ₀ ρ₁ f g n).1 (pairs M ρ₀ ρ₁ f g n).2)

/-- The solution of the scheme with initial levels `u^0 = f`, `u^1 = g`. -/
noncomputable def solve (M : ℕ) (ρ₀ ρ₁ : ℝ) (f g : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  (pairs M ρ₀ ρ₁ f g n).1

theorem solve_succ_succ (M : ℕ) (ρ₀ ρ₁ : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    solve M ρ₀ ρ₁ f g (n + 1 + 1) =
      next M ρ₀ ρ₁ (solve M ρ₀ ρ₁ f g n) (solve M ρ₀ ρ₁ f g (n + 1)) := rfl

theorem solve_isSolution (M : ℕ) (ρ₀ ρ₁ : ℝ) (f g : ℕ → ℝ) :
    IsSolution M ρ₀ ρ₁ (solve M ρ₀ ρ₁ f g) where
  interior n j hj := by
    have h3 : j ≠ M := by omega
    rw [solve_succ_succ]
    simp [next, h3]
  left n := by
    rw [solve_succ_succ]
    simp [next]
  right n := by
    rw [solve_succ_succ]
    simp [next]

/-- Hypothesis check: for every `M`, `ρ₀`, `ρ₁` and all initial levels there is a solution. -/
theorem exists_solution (M : ℕ) (ρ₀ ρ₁ : ℝ) (f g : ℕ → ℝ) :
    ∃ u, IsSolution M ρ₀ ρ₁ u ∧ u 0 = f ∧ u 1 = g :=
  ⟨solve M ρ₀ ρ₁ f g, solve_isSolution M ρ₀ ρ₁ f g, rfl, rfl⟩

/-- **C5(c), sharpness for every `N`.** For every `M` there is a solution with Dirichlet data
at `x = 0` and `ρ₁ = 0` that is still nonzero at time level `2N - 1 = 2M + 1`; so the extinction
time `2N` of `extinction` cannot be decreased for any `N = M + 1`. -/
theorem extinction_sharp (M : ℕ) :
    ∃ u, IsSolution M (-1) 0 u ∧ u 0 0 = 0 ∧ u 1 0 = 0 ∧ u (2 * M + 1) (M + 1) = 1 := by
  obtain ⟨u, hu, hf, hg⟩ :=
    exists_solution M (-1) 0 (fun _ => 0) (fun j => if j = M + 1 then 1 else 0)
  have h0 : u 0 0 = 0 := by simp [hf]
  have h1 : u 1 0 = 0 := by
    rw [hg]
    show (if (0 : ℕ) = M + 1 then (1 : ℝ) else 0) = 0
    rw [if_neg (show ¬((0 : ℕ) = M + 1) by omega)]
  refine ⟨u, hu, h0, h1, ?_⟩
  rw [extinction_last hu h0 h1, hf, hg]
  simp

end Existence

section Example

/-- Explicit solution for `M = 1` (grid `0, 1, 2`), Dirichlet at `0`, transparent at `2`:
`u^n_j = [n + j = 1] - [n = j + 1]` (a discrete d'Alembert pulse). -/
noncomputable def ex (n j : ℕ) : ℝ :=
  (if n + j = 1 then 1 else 0) - (if n = j + 1 then 1 else 0)

theorem ex_isSolution : IsSolution 1 (-1) 0 ex where
  interior n j hj := by
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [ex]
    split_ifs <;> first | (exfalso; omega) | norm_num
  left n := by
    simp only [ex]
    split_ifs <;> first | (exfalso; omega) | norm_num
  right n := by
    simp only [ex]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- The initial energy of `ex` is `1`. -/
theorem ex_energy_initial : energy 1 ex 0 = 1 := by
  norm_num [energy, a, b, ex, Finset.sum_range_succ]

/-- The extinction time `2N` in `extinction` is sharp: here `N = 2` and `u^3 ≠ 0`. -/
theorem ex_not_extinct_before : ex 3 2 ≠ 0 := by
  norm_num [ex]

/-- The hypotheses of `extinction` are satisfiable with nonzero initial energy. -/
example : IsSolution 1 (-1) 0 ex ∧ ex 0 0 = 0 ∧ ex 1 0 = 0 ∧ energy 1 ex 0 ≠ 0 := by
  refine ⟨ex_isSolution, by norm_num [ex], by norm_num [ex], ?_⟩
  rw [ex_energy_initial]
  norm_num

end Example

end UnitCourant
