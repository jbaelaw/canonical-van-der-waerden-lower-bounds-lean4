import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos190Lower

/-- The dimension in the paper at degree `2^j`, written in terms of `L = log k`. -/
noncomputable def dyadicDimension (L : ℝ) (j : ℕ) : ℕ :=
  ⌊Real.exp (L / 2) / (((2 : ℝ) ^ j + 1) ^ 2 * L ^ 6)⌋₊

theorem dyadicDimension_log_eq {k : ℝ} (hk : 0 < k) (j : ℕ) :
    dyadicDimension (Real.log k) j =
      ⌊Real.sqrt k / (((2 : ℝ) ^ j + 1) ^ 2 * (Real.log k) ^ 6)⌋₊ := by
  unfold dyadicDimension
  rw [← Real.log_sqrt hk.le, Real.exp_log (Real.sqrt_pos.2 hk)]

/-- Logarithmic size of the dimension before rounding. -/
private theorem rawDimension_log {L : ℝ} {j : ℕ} (hL : 2 ≤ L) :
    L / 2 - 2 * (j : ℝ) * Real.log 2 - 6 * Real.log L - 2 * Real.log 2 ≤
      Real.log (Real.exp (L / 2) / (((2 : ℝ) ^ j + 1) ^ 2 * L ^ 6)) := by
  let B := (2 : ℝ) ^ j
  let X := Real.exp (L / 2) / ((B + 1) ^ 2 * L ^ 6)
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have bpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have lpos : 0 < L := by linarith
  have xpos : 0 < X := by dsimp [X]; positivity
  have logB : Real.log B = j * Real.log 2 := Real.log_pow 2 j
  have hlog : Real.log (B + 1) ≤ Real.log 2 + j * Real.log 2 := by
    rw [← logB, ← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) bpos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have logX : Real.log X = L/2 - 2 * Real.log (B + 1) - 6 * Real.log L := by
    dsimp only [X]
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
    ring
  change _ ≤ Real.log X
  rw [logX]
  linarith

/-- The dyadic cutoff gives a dimension at least 64 once `L ≥ 4`. -/
theorem dyadicDimension_ge {L : ℝ} {j : ℕ} (hL : 4 ≤ L)
    (hj : (j : ℝ) * Real.log 2 ≤ L / 4 - 5 * Real.log L) :
    64 ≤ dyadicDimension L j := by
  let X := Real.exp (L / 2) / (((2 : ℝ) ^ j + 1) ^ 2 * L ^ 6)
  have lpos : 0 < L := by linarith
  have xpos : 0 < X := by dsimp [X]; positivity
  have logX := rawDimension_log (j := j) (show 2 ≤ L by linarith)
  change _ ≤ Real.log X at logX
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h64 : Real.log (64:ℝ) = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have hLlog := Real.log_le_log (by norm_num : (0:ℝ) < 4) hL
  have hX : 64 ≤ X := (Real.log_le_log_iff (by norm_num) xpos).mp (by linarith)
  apply Nat.le_floor
  norm_num only [Nat.cast_ofNat]
  exact hX

/-- The unrounded square-root scale is an upper bound throughout the iteration. -/
theorem dyadicDimension_le {L : ℝ} (j : ℕ) (hL : 1 ≤ L) :
    (dyadicDimension L j : ℝ) ≤ Real.exp (L / 2) := by
  have h := one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)
  have h' : (1:ℝ) ≤ ((2:ℝ)^j+1)^2 := one_le_pow₀ (by linarith)
  have h'' : (1:ℝ) ≤ L^6 := one_le_pow₀ hL
  have denom := one_le_mul_of_one_le_of_one_le h' h''
  exact (Nat.floor_le (by positivity)).trans (div_le_self (Real.exp_pos _).le denom)

/-- Each factor in the length iteration contributes the stated amount on the
second logarithm scale, uniformly up to the stopping degree. -/
theorem dyadicDimension_log_lower {L : ℝ} {j : ℕ} (hL : 2 ≤ L)
    (hj : (j : ℝ) * Real.log 2 ≤ L / 4 - 5 * Real.log L) :
    L / 2 - 2 * (j : ℝ) * Real.log 2 - 6 * Real.log L - Real.log 24 ≤
      Real.log ((dyadicDimension L j : ℝ) / 3) := by
  let X := Real.exp (L / 2) / (((2 : ℝ) ^ j + 1) ^ 2 * L ^ 6)
  have lpos : 0 < L := by linarith
  have xpos : 0 < X := by dsimp [X]; positivity
  have logX := rawDimension_log (j := j) hL
  change _ ≤ Real.log X at logX
  have hLlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hL
  have h2log : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : (2 : ℝ) ≤ X :=
    (Real.log_le_log_iff (by norm_num) xpos).mp (by linarith)
  have floor_half : X / 2 ≤ (dyadicDimension L j : ℝ) := by
    change X / 2 ≤ (⌊X⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one X]
  have hlower : Real.log (X/6) ≤ Real.log ((dyadicDimension L j : ℝ)/3) :=
    Real.log_le_log (by positivity) (by linarith)
  have log24 : Real.log 24 = 2 * Real.log 2 + Real.log 6 := by
    rw [show (24:ℝ) = 2^2 * 6 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [Real.log_div xpos.ne' (by norm_num)] at hlower
  rw [log24]
  linarith

end Erdos190Lower
