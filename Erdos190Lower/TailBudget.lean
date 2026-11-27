import Erdos190Lower.Iteration

namespace Erdos190Lower

open Finset Real

/-- A class of events with at most `exp A` members loses an exponential factor
once its logarithmic count is small compared to the common support lower bound. -/
theorem class_weight_le_tail {k : ℕ} {A b : ℝ}
    (hA : A ≤ log 2 / 8 * b) (hb : sqrt k / 2 ≤ b) :
    exp A * exp (-log 2 * b / 2) ≤ exp (-log 2 * sqrt k / 8) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hpos := sqrt_nonneg (k:ℝ)
  nlinarith [mul_nonneg hlog (sub_nonneg.mpr hb), mul_nonneg hlog hpos]

/-- Even `3k` classes of the indicated size fit the per-box LLL budget.
The explicit threshold applies uniformly to all admissible degrees. -/
theorem sqrt_exponential_tail {k : ℕ} (hL : 1600 ≤ log (k:ℝ)) :
    3*(k:ℝ)*exp (-log 2 * sqrt k / 8) ≤ log 2 / 8 := by
  have hk : 0 < k := by
    by_contra! hz
    have : k=0 := by omega
    norm_num [this] at hL
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let L := log (k:ℝ)
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at h ⊢; linarith
  have h0 : 0 ≤ L/4+1 := by dsimp [L]; linarith
  have e := pow_le_pow_left₀ h0 (Real.add_one_le_exp (L/4)) 2
  rw [sq (exp _), ← Real.exp_add, show L/4+L/4=L/2 by ring] at e
  rw [show exp (L/2) = sqrt k by
    dsimp [L]; rw [← Real.log_sqrt hk'.le, Real.exp_log (Real.sqrt_pos.2 hk')]] at e
  have h48 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48)
  have comp : log (48 * (k:ℝ)) ≤ log 2 * sqrt k / 8 := by
    rw [Real.log_mul (by norm_num) hk'.ne']
    change log 48 + L ≤ _
    change 1600 ≤ L at hL
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL),
      mul_nonneg (sqrt_nonneg (k:ℝ)) (sub_nonneg.mpr h2)]
  have small : exp (-log 2 * sqrt k / 8) ≤ (48*(k:ℝ))⁻¹ := by
    calc _ ≤ exp (-log (48*(k:ℝ))) := Real.exp_le_exp.mpr (by linarith)
         _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left small (show 0 ≤ 3*(k:ℝ) by positivity)
  have ident : 3*(k:ℝ)*(48*(k:ℝ))⁻¹ = 1/16 := by field_simp; ring
  rw [ident] at hmul
  linarith

/-- A finite sum over all collision-dimension and return-span classes. -/
theorem sum_class_weight_le_budget {Q : Type*} [Fintype Q] {k : ℕ}
    (hL : 1600 ≤ log (k:ℝ)) (hcard : Fintype.card Q ≤ 3*k)
    (count weight A b : Q → ℝ)
    (hc : ∀ i, count i ≤ exp (A i)) (hw : ∀ i, weight i ≤ exp (-log 2 * b i / 2))
    (hw0 : ∀ i, 0 ≤ weight i) (hA : ∀ i, A i ≤ log 2 / 8 * b i)
    (hb : ∀ i, sqrt k / 2 ≤ b i) : ∑ i, count i * weight i ≤ log 2 / 8 := by
  calc ∑ i, count i * weight i ≤ ∑ _i : Q, exp (-log 2 * sqrt k / 8) := by
         apply sum_le_sum; intro i _
         exact (mul_le_mul (hc i) (hw i) (hw0 i) (Real.exp_pos _).le).trans
           (class_weight_le_tail (hA i) (hb i))
       _ = (Fintype.card Q : ℝ) * exp (-log 2 * sqrt k / 8) := by simp
       _ ≤ 3*k*exp (-log 2 * sqrt k / 8) := by
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
       _ ≤ _ := sqrt_exponential_tail hL

/-- Use the canonical class index `Fin (s+1) ⊕ Fin k` for the bounds above. -/
theorem event_class_card_le {s k : ℕ} (hs : s ≤ k) (hk : 1 ≤ k) :
    Fintype.card (Fin (s+1) ⊕ Fin k) ≤ 3*k := by simp; omega

end Erdos190Lower
