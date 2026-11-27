import Erdos190Lower.FirstLoad
import Erdos190Lower.GlobalCount
import Erdos190Lower.CountBudget
import Erdos190Lower.LocalReturnFamily
import Erdos190Lower.ScheduleBound

namespace Erdos190Lower
open Real Finset Filter
open scoped Classical

/-- Extend the long-return count to every span class; at short spans the family is empty. -/
theorem coarse_local_class_count {k s D F h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hf : 0 < F)
    (β : Fin D → Fin F) :
    (((returnFamily s (returnCutoff k s) D F hf h).filter
      (fun w => β ∈ univ.image w)).card : ℝ) ≤ exp (200*((s:ℝ)+1)^2*D*log h) := by
  by_cases hh : returnCutoff k s < h
  · have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hq : 1 ≤ sqrt (k:ℝ) := by simpa using Real.sqrt_le_sqrt k1
    have ht : s+1 ≤ returnCutoff k s := by
      have : ((s+1:ℕ):ℝ) ≤ (returnCutoff k s : ℝ) :=
        (le_mul_of_one_le_right (by positivity) hq).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hlog : 0 ≤ log (h:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))
    have hb := local_return_words_card_le_exp (s:=s) (H:=returnCutoff k s) hf (by omega : 2≤h) (by omega : s<h) β
    apply hb.trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [show 0 ≤ ((s:ℝ)+1)^2*D*log h by positivity]
  · have hz : returnFamily s (returnCutoff k s) D F hf h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hh (mem_filter.mp hw).2.1
    simp only [hz, filter_empty, card_empty, Nat.cast_zero]
    exact (exp_pos _).le

/-- Dyadic degrees and dimensions meet all the positive-size hypotheses of the two counts. -/
theorem coarse_dyadic_sizes {k j : ℕ} (hL : 1600 ≤ log (k:ℝ)) (hj : j < dyadicSteps (log k)) :
    4 ≤ k ∧ 2^j < k ∧ 1 ≤ eventDimension k (2^j) := by
  have hk : 4 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hL <;> linarith [Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num),
      Real.log_le_self (show (0:ℝ) ≤ 3 by norm_num)]
  have hs := dyadic_degree_cap hL hj.le
  have hq : (((2^j:ℕ):ℝ)+1)^2 ≤ sqrt k := admissible_square_bound Nat.one_le_two_pow (by linarith) (by simpa using hs)
  have h2 : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hX : 0 ≤ sqrt (k:ℝ) := sqrt_nonneg _
  have hsqrt : sqrt (k:ℝ) ≤ k := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ k by omega)))
  have hb : (2:ℝ)^j < (k:ℝ) := by push_cast at hq; nlinarith [sq_nonneg ((2:ℝ)^j)]
  refine ⟨hk, by exact_mod_cast hb, ?_⟩
  rw [eventDimension_dyadic (by omega)]
  have cap := (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ dyadicSteps (log k) by exact_mod_cast hj.le)
    (show 0 ≤ log 2 by positivity)).trans (dyadicSteps_mul_log_two_le hL)
  exact le_trans (by decide : 1 ≤ 64) (dyadicDimension_ge (by linarith) cap)

/-- Apply the geometric count to all sparse words of fixed collision dimension
through a fixed box. -/
theorem coarse_global_class_count {k s D F : ℕ} (hk : 4 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hD : 1 ≤ D) (hf : 0 < F) (β : Fin D → Fin F) (m : Fin (s+1)) :
    (((globalFamily k s D F hf).filter
      (fun w => β ∈ univ.image w ∧ firstCollisionDim s w = m.val)).card : ℝ) ≤
    exp ((D:ℝ)*m*log F + 200*(D:ℝ)*((s:ℝ)+1)^3*log k) := by
  let W := (globalFamily k s D F hf).filter (fun w => β ∈ univ.image w ∧ firstCollisionDim s w = m.val)
  have hw (w) (hw : w ∈ W) := (mem_filter.mp hw).1
  have he := global_words_card_le (m:=m.val) hk hs hsk hD hf W β
    (fun w h => (mem_filter.mp (hw w h)).2.1)
    (fun w h => by obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp h).2.1; exact ⟨j,hj⟩)
    (fun _ h => (mem_filter.mp h).2.2)
  exact global_count_real (by omega) hf he

/-- A single coarse bit forces a return of factorially bounded span, uniformly
across all the dyadic degrees used in the proof of the main theorem. -/
theorem eventually_coarse_coloring : ∀ᶠ k : ℕ in atTop,
    ∀ j < dyadicSteps (log k), ∀ hf : 0 < gridWidth k (2^j),
    ∃ bit, ForcesShortReturns k (2^j) (gridWidth k (2^j)) (dyadicDimension (log k) j)
      (returnCutoff k (2^j)) hf bit := by
  filter_upwards [eventually_event_budget 200, eventually_large_log] with k hb hL
  intro j hj hf
  obtain ⟨hk,hsk,hD⟩ := coarse_dyadic_sizes hL hj
  rw [← eventDimension_dyadic (by omega : 0 < k)]
  exact firstBit_of_counted_words (C:=200) (by omega) Nat.one_le_two_pow hsk (by norm_num) hL hb.2
    (by simpa using dyadic_degree_cap hL hj.le) hf
    (coarse_global_class_count hk Nat.one_le_two_pow hsk.le hD hf)
    (fun v _h => coarse_local_class_count (by omega) Nat.one_le_two_pow hf v)

end Erdos190Lower
