import Erdos190Lower.Dimension
import Mathlib.Tactic

namespace Erdos190Lower

open Finset Real Filter

/-- The number of degree-doubling steps, expressed in terms of `L = log k`. -/
noncomputable def dyadicSteps (L : ℝ) : ℕ := ⌊(L / 4 - 5 * log L) / log 2⌋₊

private theorem half_le_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  convert Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num) using 1
  norm_num

private theorem cutoff_nonneg {L : ℝ} (hL : 1600 ≤ L) : 0 ≤ L / 4 - 5 * log L := by
  have hpos : 0 ≤ L := by linarith
  have hs := Real.sq_sqrt hpos
  have hs0 := Real.sqrt_nonneg L
  have hs40 : 40 ≤ Real.sqrt L := by nlinarith
  have hl := Real.log_le_self hs0
  rw [Real.log_sqrt hpos] at hl
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs40)]

/-- The endpoint degree satisfies the real cutoff before exponentiation. -/
theorem dyadicSteps_mul_log_two_le {L : ℝ} (hL : 1600 ≤ L) :
    (dyadicSteps L : ℝ) * log 2 ≤ L/4 - 5 * log L := by
  have ha : 0 < log (2 : ℝ) := by positivity
  exact (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (cutoff_nonneg hL) ha.le))

private theorem one_le_log_of_large {L : ℝ} (hL : 1600 ≤ L) : 1 ≤ log L := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : (2:ℝ)^2 ≤ L)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [half_le_log_two]

private theorem sum_dimension_model (L : ℝ) (t : ℕ) :
    ∑ j ∈ range t, (L/2 - 2*(j:ℝ)*log 2 - 6*log L - log 24) =
      L/2 * t - log 2 * t * (t-1 : ℝ) - t * (6*log L + log 24) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Uniform quantitative estimate for the complete dyadic sum, including its floor cutoff. -/
theorem iteration_model_lower {L : ℝ} (hL : 1600 ≤ L) :
    L^2 / (16*log 2) - 40*L*log L ≤
    ∑ j ∈ range (dyadicSteps L), (L/2 - 2*(j:ℝ)*log 2 - 6*log L - log 24) := by
  rw [sum_dimension_model]
  let a : ℝ := log 2
  let t : ℝ := dyadicSteps L
  let x : ℝ := L / (4*a)
  have ha : 0 < a := Real.log_pos (by norm_num)
  have ha' : 1/2 ≤ a := half_le_log_two
  have ha1 : a ≤ 1 := by
    change log 2 ≤ 1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hL0 : 0 ≤ L := by linarith
  have hlog := one_le_log_of_large hL
  have hlog' : 0 ≤ log L := by linarith
  have ht : t*a ≤ L/4-5*log L := dyadicSteps_mul_log_two_le hL
  have ht' : L/4-5*log L < (t+1)*a := by
    exact (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((L/4-5*log L)/a))
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hx : x * a = L / 4 := by dsimp [x]; field_simp
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have htx : t ≤ x := (le_of_mul_le_mul_right (by linarith : t*a ≤ x*a) ha)
  have hxL : x ≤ L := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr ha')]
  have hd : a*(x-t) ≤ 6*log L := by nlinarith
  have hd2 : a*(x-t)^2 ≤ 6*L*log L := by
    have h1 := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr htx)
    have h2 := mul_le_mul_of_nonneg_left (show x-t ≤ L by linarith) (show 0 ≤ 6*log L by positivity)
    nlinarith
  have h24a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)
  have hcost : t*(6*log L+log 24) ≤ 29*L*log L := by
    have e := mul_le_mul_of_nonneg_left (show 6*log L+log 24 ≤ 29*log L by linarith) ht0
    have f := mul_le_mul_of_nonneg_right (htx.trans hxL) (show 0 ≤ 29*log L by positivity)
    nlinarith
  have heq : L/2*t-a*t*(t-1) = L^2/(16*a)-a*(x-t)^2+a*t := by
    dsimp only [x]; field_simp; ring
  change L^2/(16*a)-40*L*log L ≤ L/2*t-a*t*(t-1)-t*(6*log L+log 24)
  rw [heq]
  nlinarith [mul_nonneg ha.le ht0, mul_nonneg hL0 hlog']

/-- Unrolling a sequence of lower bounds on successive log-log lengths. -/
theorem telescope_iteration {V W : ℕ → ℝ} (t : ℕ)
    (hstep : ∀ j < t, W j + V (j+1) ≤ V j) :
    (∑ j ∈ range t, W j) + V t ≤ V 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have h := ih (fun j hj => hstep j (by omega))
    linarith [hstep t (by omega)]

/-- The sum in the manuscript, with its actual integer dimensions. -/
theorem dyadic_dimension_sum_lower {L : ℝ} (hL : 1600 ≤ L) :
    L^2 / (16*log 2) - 40*L*log L ≤
    ∑ j ∈ range (dyadicSteps L), log ((dyadicDimension L j : ℝ)/3) := by
  apply (iteration_model_lower hL).trans
  apply Finset.sum_le_sum
  intro j hj
  have hcast : (j : ℝ) ≤ (dyadicSteps L : ℝ) := by
    exact_mod_cast (Finset.mem_range.mp hj).le
  exact dyadicDimension_log_lower (by linarith) <|
    (mul_le_mul_of_nonneg_right hcast (Real.log_nonneg (by norm_num))).trans
      (dyadicSteps_mul_log_two_le hL)

/-- Application to a sequence of logarithmic lengths satisfying the growth estimate. -/
theorem iteration_length_lower {L : ℝ} (hL : 1600 ≤ L) (M : ℕ → ℕ)
    (hbase : 0 ≤ log (log (M (dyadicSteps L) : ℝ)))
    (hgrowth : ∀ j < dyadicSteps L,
      0 < (dyadicDimension L j : ℝ)/3 * log (M (j+1) : ℝ) ∧
      (dyadicDimension L j : ℝ)/3 * log (M (j+1) : ℝ) ≤ log (M j : ℝ)) :
    L^2 / (16*log 2) - 40*L*log L ≤ log (log (M 0 : ℝ)) := by
  have hstep (j : ℕ) (hj : j < dyadicSteps L) :
      log ((dyadicDimension L j : ℝ)/3) + log (log (M (j+1) : ℝ)) ≤ log (log (M j : ℝ)) := by
    obtain ⟨hp, hle⟩ := hgrowth j hj
    have p₁ : (dyadicDimension L j : ℝ)/3 ≠ 0 := left_ne_zero_of_mul hp.ne'
    have p₂ : log (M (j+1) : ℝ) ≠ 0 := right_ne_zero_of_mul hp.ne'
    rw [← Real.log_mul p₁ p₂]
    exact Real.log_le_log hp hle
  exact (dyadic_dimension_sum_lower hL).trans <| (le_add_of_nonneg_right hbase).trans
    (telescope_iteration (V := fun j => log (log (M j : ℝ)))
      (W := fun j => log ((dyadicDimension L j : ℝ)/3)) (dyadicSteps L) hstep)

/-- The terminal degree is small enough for the elementary random two-coloring. -/
theorem dyadic_terminal_degree_size {k : ℕ} (hL : 1600 ≤ log (k : ℝ)) :
    let s : ℕ := 2 ^ dyadicSteps (log (k : ℝ))
    8 * (s : ℝ) * (s + 1) ≤ Real.sqrt k := by
  let L := log (k : ℝ)
  let t := dyadicSteps L
  let S := (2:ℝ)^t
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hSpos : 0 < S := by positivity
  have hk : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    norm_num [hk0] at hL
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcap := dyadicSteps_mul_log_two_le hL
  have hlog := one_le_log_of_large hL
  have h16 : log (16:ℝ) ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e : 16 * S^2 ≤ Real.sqrt k := by
    apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.2 hkr)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_sqrt hkr.le]
    have hlogs : log S = (t:ℝ)*log 2 := Real.log_pow _ _
    rw [hlogs]; norm_num; dsimp [t,L] at *; linarith
  dsimp only; push_cast
  change 8*S*(S+1) ≤ Real.sqrt k
  nlinarith [mul_nonneg hSpos.le (sub_nonneg.mpr hS)]

/-- The entire construction uses fewer than `k` colors. -/
theorem dyadic_palette_lt {k : ℕ} (hL : 1600 ≤ log (k : ℝ)) :
    2 * 4 ^ dyadicSteps (log (k : ℝ)) < k := by
  have hk : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    norm_num [hk0] at hL
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := dyadicSteps_mul_log_two_le hL
  have hc := one_le_log_of_large hL
  let t := dyadicSteps (log (k : ℝ))
  have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  have : (2:ℝ)*4^t < (k:ℝ) := by
    apply (Real.log_lt_log_iff (by positivity) hk').mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, h4]
    dsimp [t]; nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact_mod_cast this

/-- The terminal interval is already large enough for every Bertrand step. -/
theorem dyadic_terminal_length_ge {k : ℕ} (hL : 1600 ≤ log (k : ℝ)) :
    (16*k)^3 ≤ ⌊Real.exp (Real.sqrt k)⌋₊ := by
  have hk : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    norm_num [hk0] at hL
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let L := log (k : ℝ)
  have h0 : 0 ≤ L/4 + 1 := by dsimp [L]; linarith
  have h1 := Real.add_one_le_exp (L/4)
  have h2 := pow_le_pow_left₀ h0 h1 2
  have hsq : (Real.exp (L/4))^2 = Real.sqrt k := by
    rw [sq, ← Real.exp_add, show L/4+L/4 = L/2 by ring]
    rw [← Real.log_sqrt hk'.le, Real.exp_log (Real.sqrt_pos.2 hk')]
  rw [hsq] at h2
  have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  have estimate : 3*(log 16 + log (k:ℝ)) ≤ sqrt k := by
    change 1600 ≤ L at hL; change 3*(log 16 + L) ≤ _
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)]
  apply Nat.le_floor
  push_cast
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_mul (by norm_num) hk'.ne', Real.log_exp]; exact_mod_cast estimate

theorem eventually_large_log : ∀ᶠ k : ℕ in Filter.atTop, 1600 ≤ log (k : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1600

end Erdos190Lower
