import Erdos190Lower.Iteration
import Erdos190Lower.Lengths
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos190Lower

open Real

private theorem k_pos {k : ℕ} (hk : 1600 ≤ log (k:ℝ)) : 0 < k := by
  by_contra! h
  have h' : k = 0 := by omega
  norm_num [h'] at hk

private theorem degree_log_cap {L : ℝ} (hL : 1600 ≤ L) {j : ℕ} (hj : j ≤ dyadicSteps L) :
    j * log (2:ℝ) ≤ L/4 - 5*log L :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Real.log_nonneg (by norm_num))).trans
    (dyadicSteps_mul_log_two_le hL)

/-- Every degree in the schedule meets the size restriction in Proposition 1.2. -/
theorem dyadic_degree_cap {k : ℕ} (hL : 1600 ≤ log (k:ℝ)) {j : ℕ}
    (hj : j ≤ dyadicSteps (log k)) :
    (2:ℝ)^j ≤ (k:ℝ)^(1/4:ℝ)/(log (k:ℝ))^5 := by
  have hk : (0:ℝ) < k := by exact_mod_cast k_pos hL
  have hlog : 0 < log (k:ℝ) := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hk, Real.log_pow, Real.log_pow]
  have h := degree_log_cap hL hj
  norm_num; linarith

/-- A realized prime schedule with both log-log estimates, using exactly the
terminal length, number of iterations, and dyadic dimensions of the paper. -/
theorem exists_paper_schedule {k : ℕ} (hL : 1600 ≤ log (k:ℝ)) :
    ∃ a : LengthSchedule k (dyadicSteps (log k)) ⌊Real.exp (Real.sqrt k)⌋₊
        (dyadicDimension (log k)),
      (log (k:ℝ))^2/(16*log 2)-40*log k*log (log k) ≤ log (log (a.length 0 : ℝ)) ∧
      ∀ j ≤ dyadicSteps (log k), log (log (a.length j : ℝ)) ≤ (log k)^2 := by
  let L := log (k:ℝ)
  let t := dyadicSteps L
  let B := ⌊Real.exp (sqrt k)⌋₊
  let D := dyadicDimension L
  have hk := k_pos hL
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hbase : (16*k)^3 ≤ B := dyadic_terminal_length_ge hL
  have hB : 4 ≤ B := by
    have : (16*1)^3 ≤ (16*k)^3 := by gcongr; omega
    omega
  have hdim (j : ℕ) (hj : j<t) : 3 ≤ D j ∧ D j ≤ k := by
    constructor
    · have := dyadicDimension_ge (by dsimp [L]; linarith : 4 ≤ L) (degree_log_cap hL hj.le)
      dsimp [D,L] at *; omega
    · have h := dyadicDimension_le j (by dsimp [L]; linarith : 1 ≤ L)
      dsimp [L] at h
      rw [← Real.log_sqrt (Nat.cast_nonneg k), Real.exp_log (Real.sqrt_pos.2 (by positivity))] at h
      exact_mod_cast h.trans (Real.sqrt_le_self_iff.mpr (Or.inr hk'))
  obtain ⟨a⟩ := exists_length_schedule hbase t D hdim
  have hBpos : 1 < B := by omega
  have hB' : (4:ℝ) ≤ B := by exact_mod_cast hB
  have hhalf := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at hhalf
  have hbaseLog : 0 ≤ log (log (B:ℝ)) := by
    apply Real.log_nonneg
    have h4 := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith : (2:ℝ)^2 ≤ B)
    rw [Real.log_pow] at h4; norm_num at h4; linarith
  refine ⟨a, ?_, ?_⟩
  · apply iteration_length_lower hL
    · rw [a.terminal]; exact hbaseLog
    · intro j hj
      change j < t at hj
      have hd := (hdim j hj).1
      have hd' : 0 < (D j:ℝ) := by exact_mod_cast (by omega : 0 < D j)
      have hn := hBpos.trans_le (a.lower (j+1) (by omega))
      have hp := Real.log_pos (by exact_mod_cast hn : 1 < (a.length (j+1):ℝ))
      exact ⟨mul_pos (div_pos hd' (by norm_num)) hp, (a.log_step (by omega) hj).1⟩
  · intro j hj
    have ht := degree_log_cap hL (le_refl (dyadicSteps L))
    have hn : 0 ≤ log L := Real.log_nonneg (by dsimp [L]; linarith)
    have hc : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
    have htwo : (1:ℝ)/2 ≤ log 2 := by linarith
    have ht' : (t:ℝ) ≤ L := by
      change (t:ℝ)*log 2 ≤ L/4 - 5*log L at ht
      dsimp only [L] at *
      nlinarith [mul_nonneg hc (sub_nonneg.mpr htwo)]
    apply a.loglog_upper hBpos (by dsimp [L]; linarith : 1 ≤ L) (terminal_loglog_upper hBpos) ht' _ hj
    intro i _; exact dyadicDimension_le i (by dsimp [L]; linarith)

end Erdos190Lower
