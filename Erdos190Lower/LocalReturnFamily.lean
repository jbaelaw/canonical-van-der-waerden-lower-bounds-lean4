import Erdos190Lower.FirstFamilies
import Erdos190Lower.ReturnCount
import Erdos190Lower.ReturnBudget

/-! Per-box incidence count for the local return events of the coarse partition. -/
namespace Erdos190Lower
open Finset Polynomial
open scoped Classical

private theorem window_embeds {B : Type*} {k s : ℕ} {w : Fin k → B} {a z : Fin k}
    (hw : ReturnWindow w s a z) : ∃ u : Fin (s+1) ↪ Fin k, ∀ j, w (u j) = w (u 0) := by
  obtain ⟨S,hc,_,_,hs⟩ := hw
  let e : Fin (s+1) ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let u : Fin (s+1) ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨u,fun j => ?_⟩
  exact ((hs _ (e j).property).2.2).trans ((hs _ (e 0).property).2.2).symm

/-- A vector word meeting β projects to a scalar anchored return word in every
coordinate. The tuple of these projections determines the entire vector word. -/
theorem returnFamily_card_le_of_scalar {s H D F h R : ℕ} (hf : 0 < F) (β : Fin D → Fin F)
    (scalar : ∀ (c : Fin F) (W : Finset (Fin (h+1) → Fin F)),
      (∀ w ∈ W, (∃ p : ℝ[X], p.natDegree ≤ s ∧ ∀ j,
          (w j).val = boxIndex F (p.eval (j.val:ℝ))) ∧
        (∃ j, w j = c) ∧ (∃ u : Fin (s+1) ↪ Fin (h+1), ∀ t, w (u t) = w (u 0))) →
      W.card ≤ R) :
    ((returnFamily s H D F hf h).filter (fun w => β ∈ univ.image w)).card ≤ R ^ D := by
  classical
  let W := (returnFamily s H D F hf h).filter (fun w => β ∈ univ.image w)
  let proj (i : Fin D) (w : Fin (h+1) → Fin D → Fin F) := fun j => w j i
  let V (i : Fin D) := W.image (proj i)
  have bound (i : Fin D) : (V i).card ≤ R := by
    apply scalar (β i)
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨hfam, hb⟩ := mem_filter.mp hw
    obtain ⟨_,hp,hr,_⟩ := (mem_filter.mp hfam).2
    obtain ⟨u,hu⟩ := window_embeds hr
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    refine ⟨?_,⟨j, congrFun hj i⟩,⟨u,fun t => congrFun (hu t) i⟩⟩
    obtain ⟨p,hd,rfl⟩ := hp
    exact ⟨p i,hd i,fun _ => rfl⟩
  let encode (w : ↥W) (i : Fin D) : ↥(V i) := ⟨proj i w.val,mem_image_of_mem _ w.property⟩
  have hinj : Function.Injective encode := by
    intro w v heq
    apply Subtype.ext
    funext j i
    exact congrFun (congrArg Subtype.val (congrFun heq i)) j
  calc
    W.card = Fintype.card ↥W := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (∀ i, ↥(V i)) := Fintype.card_le_of_injective encode hinj
    _ = ∏ i, (V i).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _ : Fin D, R := prod_le_prod (by simp) (fun i _ => bound i)
    _ = _ := by simp

/-- The full D-dimensional count for a fixed local span and a fixed box. -/
theorem local_return_words_card_le {s H D F h : ℕ} (hf : 0 < F) (β : Fin D → Fin F) :
    ((returnFamily s H D F hf h).filter (fun w => β ∈ univ.image w)).card ≤
      scalarReturnBound (h+1) s ^ D :=
  returnFamily_card_le_of_scalar hf β (scalar_return_words_card_le hf)

/-- Uniform exponential incidence estimate used in the local-lemma budget. -/
theorem local_return_words_card_le_exp {s H D F h : ℕ} (hf : 0 < F) (hh : 2 ≤ h)
    (hs : s < h) (β : Fin D → Fin F) :
    (((returnFamily s H D F hf h).filter (fun w => β ∈ univ.image w)).card : ℝ) ≤
      Real.exp (20*(D:ℝ)*((s:ℝ)+1)^2*Real.log (h:ℝ)) := by
  let n := ((returnFamily s H D F hf h).filter (fun w => β ∈ univ.image w)).card
  change (n:ℝ) ≤ _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simpa [hn] using (Real.exp_pos (20*(D:ℝ)*((s:ℝ)+1)^2*Real.log (h:ℝ))).le
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast hn)).mp
      (returnCode_log_budget hh hs (local_return_words_card_le hf β))

end Erdos190Lower
