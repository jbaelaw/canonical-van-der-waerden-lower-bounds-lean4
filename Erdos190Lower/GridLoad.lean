import Erdos190Lower.LocalLemma
import Erdos190Lower.TailBudget

namespace Erdos190Lower
open Finset Real

/-- Grouping by collision dimension or return length costs at most one exponential
 tail per class. In particular, an empty class needs no artificial support lower bound. -/
theorem box_load_of_event_log_counts {B I Q : Type*} [Fintype I] [Fintype Q]
    [DecidableEq B] [DecidableEq Q] {k : ℕ} (hL : 1600 ≤ log (k:ℝ))
    (hclasses : Fintype.card Q ≤ 3*k) (support : I → Finset B) (kind : I → Q)
    (A : Q → ℝ) (v : B)
    (hc : ∀ q, (((univ.filter (fun i => v ∈ support i)).filter
      (fun i => kind i = q)).card : ℝ) ≤ exp (A q))
    (hb : ∀ i, v ∈ support i → A (kind i) ≤ log 2/8 * (support i).card ∧
      sqrt k ≤ ((support i).card:ℝ)) :
    ∑ i ∈ univ.filter (fun i => v ∈ support i), boxWeight (support i).card ≤ log 2/8 := by
  let w := fun q => exp (- A q - log 2 * sqrt k / 8)
  have hlog : 0 ≤ log (2:ℝ) := Real.log_nonneg (by norm_num)
  refine (box_load_of_class_counts support kind v (fun q => exp (A q)) w hc ?_
    (fun _ => (exp_pos _).le)).trans ?_
  · intro i hi
    obtain ⟨ha,h⟩ := hb i hi
    apply exp_le_exp.mpr
    nlinarith only [ha, mul_le_mul_of_nonneg_left h hlog, mul_nonneg hlog (sqrt_nonneg (k:ℝ))]
  · calc ∑ q, exp (A q)*w q = ∑ _q : Q, exp (-log 2 * sqrt k / 8) := by
           apply sum_congr rfl; intro q _; dsimp [w]; rw [← Real.exp_add]; congr 1; ring
         _ ≤ 3*(k:ℝ)*exp (-log 2 * sqrt k / 8) := by
           simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right (by exact_mod_cast hclasses) (exp_pos _).le
         _ ≤ _ := sqrt_exponential_tail hL

end Erdos190Lower
