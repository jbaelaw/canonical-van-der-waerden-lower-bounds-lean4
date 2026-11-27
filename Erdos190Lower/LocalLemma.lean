import Mathlib
import ProbMethodCombinatorics.LocalLemma

/-! A per-box incidence criterion for simultaneously avoiding monochromatic words.
The index type may contain distinct words with the same underlying set of boxes. -/

open Finset MeasureTheory ProbMethodCombinatorics

namespace Erdos190Lower

/-- Weight of an event involving `b` distinct boxes. -/
noncomputable def boxWeight (b : ℕ) : ℝ := Real.exp (-Real.log 2 * b / 2)

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  apply le_trans _ (Real.add_one_le_exp (2*x))
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)]
  nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)]

private theorem exp_sum_weights_le_prod {I : Type*} (S : Finset I) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ S, w i) ≤ ∏ i ∈ S, (1 - w i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
    (fun i _ => exp_neg_two_mul_le_one_sub (hw i) (hw' i))

/-- If the total event weight at every box is at most `log 2 / 8`, a two-coloring
splits every prescribed support of size at least four. -/
theorem exists_splitting_box_coloring {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B]
    (support : I → Finset B) (hsize : ∀ i, 4 ≤ (support i).card)
    (hload : ∀ v, ∑ i ∈ Finset.univ.filter (fun i => v ∈ support i),
      boxWeight (support i).card ≤ Real.log 2 / 8) :
    ∃ c : B → Bool, ∀ i, ∃ u ∈ support i, ∃ v ∈ support i, c u ≠ c v := by
  classical
  let w : I → ℝ := fun i => boxWeight (support i).card
  let N : I → Finset I := fun i => univ.filter (fun j => j ≠ i ∧ ((support i) ∩ (support j)).Nonempty)
  let A : I → Set (B → Bool) := fun i => {x | ∃ b : Bool, ∀ u ∈ support i, x u = b}
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw i : 0 < w i := Real.exp_pos _
  have hw' i : w i ≤ 1 / 2 := by
    have hb : (4:ℝ) ≤ (support i).card := by exact_mod_cast hsize i
    unfold w boxWeight
    calc _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hb hlog.le])
         _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hA i (x y : B → Bool) (hxy : ∀ v ∈ support i, x v = y v) : x ∈ A i ↔ y ∈ A i := by
    change (∃ b, ∀ u ∈ support i, x u = b) ↔ (∃ b, ∀ u ∈ support i, y u = b)
    exact exists_congr fun b => forall_congr' fun u => forall_congr' fun hu => by rw [hxy u hu]
  have hdep : IsDependencyGraph (uniformColoring B) A N := by
    intro i S hs f
    apply uniformColoring_inter_eq_mul (support i) _ _ (hA i)
    intro x y hxy
    simp only [pattern, Set.mem_iInter]
    apply forall_congr'; intro j; apply forall_congr'; intro hj
    have hjn := hs j hj
    have hdis : Disjoint (support i) (support j) := by
      by_contra h
      exact hjn.2 (mem_filter.mpr ⟨mem_univ _, hjn.1, not_disjoint_iff_nonempty_inter.mp h⟩)
    have hi := hA j x y fun u hu => hxy u fun h => (disjoint_left.mp hdis h) hu
    split <;> first | exact hi | exact not_congr hi
  have hp i : (uniformColoring B (A i)).toReal ≤ 2 * ((2 : ℝ)⁻¹) ^ (support i).card := by
    have hu : A i = {x : B → Bool | ∀ u ∈ support i, x u = false} ∪
        {x : B → Bool | ∀ u ∈ support i, x u = true} := by
      ext x; change (∃ b : Bool, _) ↔ _
      constructor
      · rintro ⟨b, hb⟩; cases b
        · exact Or.inl hb
        · exact Or.inr hb
      · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
    rw [hu]
    apply le_trans (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le _ _))
    rw [uniformColoring_const, uniformColoring_const, ← two_mul]
    simp
  have hsum i : ∑ j ∈ N i, w j ≤ (support i).card * (Real.log 2 / 8) := by
    let g (j : I) (v : B) : ℝ := if v ∈ support j then w j else 0
    have hg j v : 0 ≤ g j v := by
      dsimp [g]; split
      · exact (hw j).le
      · exact le_rfl
    calc ∑ j ∈ N i, w j ≤ ∑ j ∈ N i, ∑ v ∈ support i, g j v := by
           apply sum_le_sum; intro j hj
           obtain ⟨v,hv⟩ := (mem_filter.mp hj).2.2
           obtain ⟨hvi,hvj⟩ := mem_inter.mp hv
           exact (show w j = g j v by simp [g,hvj]).le.trans (single_le_sum (fun v _ => hg j v) hvi)
         _ = ∑ v ∈ support i, ∑ j ∈ N i, g j v := Finset.sum_comm
         _ ≤ ∑ v ∈ support i, Real.log 2 / 8 := by
           apply sum_le_sum; intro v _
           refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j v)).trans ?_
           simpa [g,Finset.sum_filter,w] using hload v
         _ = _ := by simp
  have hbound i : (uniformColoring B (A i)).toReal ≤ w i * ∏ j ∈ N i, (1-w j) := by
    refine (hp i).trans ?_
    have hb : (4:ℝ) ≤ (support i).card := by exact_mod_cast hsize i
    calc 2 * (2:ℝ)⁻¹ ^ (support i).card = Real.exp (Real.log 2 - Real.log 2 * (support i).card) := by
           rw [Real.exp_sub, mul_comm (Real.log 2), Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow,div_eq_mul_inv]
         _ ≤ Real.exp (-Real.log 2 * (support i).card / 2 - 2 * ∑ j ∈ N i, w j) := by
           apply Real.exp_le_exp.mpr
           nlinarith [hsum i, mul_le_mul_of_nonneg_left hb hlog.le]
         _ = w i * Real.exp (-2 * ∑ j ∈ N i, w j) := by rw [show w i = Real.exp (-Real.log 2 * (support i).card / 2) from rfl, ← Real.exp_add]; congr 1; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (exp_sum_weights_le_prod _ _ (fun j => (hw j).le) hw') (hw i).le
  have hlll := lovasz_local_lemma A (fun i => (Set.toFinite _).measurableSet) N hdep w
    (fun i => (hw i).le) (fun i => by linarith [hw' i]) hbound
  have hpos : 0 < ∏ i, (1 - w i) := prod_pos (fun i _ => by linarith [hw' i])
  obtain ⟨c,hc⟩ : (⋂ i, (A i)ᶜ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h] at hlll; simp at hlll; linarith
  refine ⟨c, fun i => ?_⟩
  by_contra! heq
  have hn : 0 < (support i).card := by grind
  obtain ⟨u,hu⟩ := card_pos.mp hn
  exact (Set.mem_iInter.mp hc i) ⟨c u, fun v hv => heq v hv u hu⟩


/-- Aggregate the event bounds by class. A class may encode a collision dimension
or a return-window length. Only events incident to the chosen box are counted. -/
theorem box_load_of_class_counts {B I Q : Type*} [Fintype I] [Fintype Q]
    [DecidableEq B] [DecidableEq Q] (support : I → Finset B) (kind : I → Q)
    (v : B) (count weight : Q → ℝ)
    (hcount : ∀ q, (((univ.filter (fun i => v ∈ support i)).filter
      (fun i => kind i = q)).card : ℝ) ≤ count q)
    (hweight : ∀ i, v ∈ support i → boxWeight (support i).card ≤ weight (kind i))
    (hw : ∀ q, 0 ≤ weight q) :
    ∑ i ∈ univ.filter (fun i => v ∈ support i), boxWeight (support i).card ≤
      ∑ q, count q * weight q := by
  let S := univ.filter (fun i => v ∈ support i)
  let w := fun i => boxWeight (support i).card
  have hm : ∀ i ∈ S, kind i ∈ (univ : Finset Q) := fun _ _ => mem_univ _
  change ∑ i ∈ S, w i ≤ _
  rw [← sum_fiberwise_of_maps_to hm w]
  refine sum_le_sum (fun q _ => ?_)
  calc (∑ i ∈ S.filter (fun i => kind i = q), w i)
      ≤ ∑ _i ∈ S.filter (fun i => kind i = q), weight q := by
        apply sum_le_sum; intro i hi
        have h := mem_filter.mp hi
        exact h.2 ▸ hweight i (mem_filter.mp h.1).2
    _ = _ := by simp [S]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcount q) (hw q)

end Erdos190Lower
