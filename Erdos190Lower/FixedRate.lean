import Erdos190Lower.ScheduleBound

namespace Erdos190Lower
open Real Filter

/-- Any fixed number of iterations is available for all sufficiently large lengths. -/
theorem eventually_fixed_admissible (t : ℕ) : ∀ᶠ k : ℕ in atTop,
    t ≤ dyadicSteps (log (k:ℝ)) ∧ (t:ℝ)+2 ≤ log k := by
  have htend : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (max 6400 (max (8*(t:ℝ)*log 2) (t+2)))] with k hk
  let L := log (k:ℝ)
  change max 6400 (max (8*(t:ℝ)*log 2) (t+2)) ≤ L at hk
  obtain ⟨hL,ht,ht'⟩ := (max_le_iff.mp hk).imp_right max_le_iff.mp
  refine ⟨?_,ht'⟩
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  change (t:ℝ)*log 2 ≤ L/4-5*log L
  have hL0 : 0 ≤ L := by linarith
  have hs := Real.sq_sqrt hL0
  have hp := Real.sqrt_nonneg L
  have h80 : 80 ≤ sqrt L := by nlinarith only [hs,hL,hp]
  have hlog := Real.log_le_self hp
  rw [Real.log_sqrt hL0] at hlog
  nlinarith only [ht,hs,hlog,mul_nonneg hp (sub_nonneg.mpr h80)]

private def fixedLoss (t : ℕ) : ℝ := 24 * (2:ℝ)^(2*t)

/-- The constant in the fixed-palette growth bound, for a terminal gain `b*k`. -/
noncomputable def fixedRateConstant (t : ℕ) (b : ℝ) : ℝ := b/(fixedLoss t)^t

theorem fixedRateConstant_pos (t : ℕ) {b : ℝ} (hb : 0 < b) : 0 < fixedRateConstant t b := by
  unfold fixedRateConstant fixedLoss; positivity

private theorem fixed_gain {k t : ℕ} (hL : 1600 ≤ log (k:ℝ))
    (ht : t ≤ dyadicSteps (log k)) {j : ℕ} (hj : j ≤ t) :
    sqrt k / (fixedLoss t * (log (k:ℝ))^6) ≤ (dyadicDimension (log k) j:ℝ)/3 := by
  let L := log (k:ℝ)
  change 1600 ≤ L at hL
  have htwo : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hc : (j:ℝ)*log 2 ≤ L/4-5*log L :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.trans ht) htwo).trans
      (dyadicSteps_mul_log_two_le hL)
  have hd := dyadicDimension_ge (by linarith : 4≤L) hc
  have hk : 0 < k := by
    by_contra! hz
    have : k=0 := by omega
    norm_num [L,this] at hL
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hlog : 0 < L := by linarith
  have hdim : 0 < (dyadicDimension L j : ℝ) := by exact_mod_cast (by omega : 0 < dyadicDimension L j)
  have hloss : 0 < fixedLoss t := by unfold fixedLoss; positivity
  apply (Real.log_le_log_iff (div_pos (sqrt_pos.2 hkr) (mul_pos hloss (pow_pos hlog _))) (div_pos hdim (by norm_num))).mp
  have hgain := dyadicDimension_log_lower (by linarith : 2≤L) hc
  have he : log (fixedLoss t) = log 24 + 2*(t:ℝ)*log 2 := by
    rw [fixedLoss,Real.log_mul (by norm_num) (by positivity),Real.log_pow]; push_cast; ring
  rw [Real.log_div (sqrt_pos.2 hkr).ne' (mul_pos hloss (pow_pos hlog _)).ne',
    Real.log_mul hloss.ne' (pow_pos hlog _).ne',Real.log_pow,Real.log_sqrt hkr.le,he]
  have hdiff := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ t) htwo
  change L/2 - (log 24 + 2*t*log 2 + (6:ℕ)*log L) ≤ _
  push_cast; linarith only [hgain,hdiff]

/-- Lower bound for the actual outer length for each fixed number of lifting steps. -/
theorem fixed_length_rate {k t B : ℕ} {b : ℝ}
    (a : LengthSchedule k t B (dyadicDimension (Real.log k)))
    (hL : 1600 ≤ log (k:ℝ)) (ht : t ≤ dyadicSteps (log k)) (hB : 1 < B)
    (_hb : 0 < b) (hbase : b * (k:ℝ) ≤ log (B:ℝ)) :
    fixedRateConstant t b * (k:ℝ)^(1+(t:ℝ)/2)/(log (k:ℝ))^(6*t) ≤ log (a.length 0:ℝ) := by
  have hk : 0 < k := by
    by_contra! hz
    have : k=0 := by omega
    norm_num [this] at hL
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl : 0 < log (k:ℝ) := by linarith
  have hA : 0 < fixedLoss t := by unfold fixedLoss; positivity
  let g := sqrt k / (fixedLoss t * (log (k:ℝ))^6)
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hstep (j : ℕ) (hj : j<t) : g * log (a.length (j+1):ℝ) ≤ log (a.length j:ℝ) := by
    have hp := Real.log_nonneg (by exact_mod_cast (hB.le.trans (a.lower (j+1) (by omega))) : (1:ℝ) ≤ a.length (j+1))
    exact (mul_le_mul_of_nonneg_right (fixed_gain hL ht hj.le) hp).trans (a.log_step (by omega) hj).1
  have hin (j : ℕ) (hj : j≤t) : g^(t-j)*(b*k) ≤ log (a.length j:ℝ) := by
    induction hj using Nat.decreasingInduction with
    | self => simpa [a.terminal] using hbase
    | of_succ j hj ih =>
      rw [show t-j=t-(j+1)+1 by omega, pow_succ]
      calc _ = g * (g^(t-(j+1))*(b*k)) := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left ih hg).trans (hstep j hj)
  have hpow : (k:ℝ)^(1+(t:ℝ)/2) = k*(sqrt k)^t := by
    rw [Real.rpow_add hk', Real.rpow_one, show (t:ℝ)/2 = (1/2:ℝ)*t by ring,
      Real.rpow_mul_natCast hk'.le, ← Real.sqrt_eq_rpow]
  rw [hpow, fixedRateConstant, pow_mul]
  have h := hin 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h
  apply le_trans _ h
  apply le_of_eq
  dsimp [g]; rw [div_pow, mul_pow]
  ring

end Erdos190Lower
