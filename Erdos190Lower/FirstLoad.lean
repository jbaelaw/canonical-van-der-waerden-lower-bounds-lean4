import Erdos190Lower.GridLoad
import Erdos190Lower.GlobalWords
import Erdos190Lower.EventBudgets
import Erdos190Lower.CoarseSupport
import Erdos190Lower.FirstColoring

/-! Per-box incidence estimates for the global and return-word event families. -/
namespace Erdos190Lower
open Finset Real
open scoped Classical

/-- Lemma 2.1 with its actual visited boxes as parts, regardless of the size
of the ambient set of boxes. -/
theorem collision_dimension_visited {k s : ℕ} {B : Type*} [DecidableEq B]
    (w : Fin k → B) (hs : 0 < s) (hsk : s < k) :
    1 + Module.finrank ℝ (collisionSpace s (fun i : Fin k => (i.val:ℝ)) w) * ((k-1)/s) ≤
      (univ.image w).card := by
  let S := univ.image w
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let g (i : Fin k) : ↥S := ⟨w i, mem_image_of_mem w (mem_univ i)⟩
  have hg : Function.Surjective g := by
    rintro ⟨v,hv⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp hv
    exact ⟨i, Subtype.ext hi⟩
  let x := fun i : Fin k => (i.val:ℝ)
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  have heq i j : e (g i) = e (g j) ↔ w i = w j := by rw [e.injective.eq_iff]; exact Subtype.ext_iff
  have hspace : collisionSpace s x (e ∘ g) = collisionSpace s x w := by
    ext p; change (_ ∧ _ ∧ RespectsParts x (e ∘ g) p) ↔ (_ ∧ _ ∧ RespectsParts x w p)
    simp only [RespectsParts, Function.comp_apply, heq]
  have h := collision_dimension x hx (e ∘ g) (e.surjective.comp hg) hs hsk
  rwa [hspace] at h

noncomputable def firstCollisionDim {k B : ℕ} {F : ℕ} (s : ℕ) (w : Fin k → Fin B → Fin F) : ℕ :=
  Module.finrank ℝ (collisionSpace s (fun j : Fin k => (j.val:ℝ)) w)

noncomputable def firstKind {k s H D F : ℕ} {hf : 0<F} :
    FirstEvent k s H D F hf → Fin (s+1) ⊕ Fin k
  | .inl v => .inl ⟨firstCollisionDim s v.val, by
      have h := collisionMatrix_rank_add (s:=s) (fun i : Fin k => (i.val:ℝ)) v.val
      unfold firstCollisionDim; omega⟩
  | .inr ⟨h,_⟩ => .inr h

private theorem count_via_decoder {X Y : Type*} [DecidableEq X] (S : Finset X) (T : Finset Y)
    (f : T → X) (hf : ∀ e ∈ S, ∃ w : T, f w = e) : S.card ≤ T.card := by
  calc _ ≤ (univ.image f).card := card_le_card (fun e he =>
         (hf e he).elim (fun w h => mem_image.mpr ⟨w,mem_univ _,h⟩))
       _ ≤ (univ : Finset T).card := card_image_le
       _ = _ := by simp

/-- A count of raw words in a collision stratum bounds the number of corresponding
labelled events. -/
private theorem firstKind_global_count {k s H D F : ℕ} {hf : 0<F} (v : Fin D → Fin F) (m : Fin (s+1)) :
    (((univ : Finset (FirstEvent k s H D F hf)).filter (fun e => v ∈ firstEventSupport e)).filter
      (fun e => firstKind e = .inl m)).card ≤
      ((globalFamily k s D F hf).filter (fun w => v ∈ univ.image w ∧ firstCollisionDim s w = m.val)).card := by
  apply count_via_decoder _ _ (fun w => Sum.inl ⟨w.val,(mem_filter.mp w.property).1⟩)
  intro e he
  obtain ⟨hv,hm⟩ := mem_filter.mp he
  have hv' := (mem_filter.mp hv).2
  cases e with
  | inl w =>
    have heq := Sum.inl.inj hm
    exact ⟨⟨w.val,mem_filter.mpr ⟨w.property,hv',congrArg Fin.val heq⟩⟩,rfl⟩
  | inr e => cases e; contradiction

/-- Translating the window has already been accounted for in the local word;
there is no extra factor k for a choice of window position. -/
private theorem firstKind_local_count {k s H D F : ℕ} {hf : 0<F} (v : Fin D → Fin F) (h : Fin k) :
    (((univ : Finset (FirstEvent k s H D F hf)).filter (fun e => v ∈ firstEventSupport e)).filter
      (fun e => firstKind e = .inr h)).card ≤
      ((returnFamily s H D F hf h.val).filter (fun w => v ∈ univ.image w)).card := by
  apply count_via_decoder _ _ (fun w => Sum.inr ⟨h,⟨w.val,(mem_filter.mp w.property).1⟩⟩)
  intro e he
  obtain ⟨hv,hm⟩ := mem_filter.mp he
  have hv' := (mem_filter.mp hv).2
  cases e with
  | inl w => contradiction
  | inr e =>
    obtain ⟨j,w⟩ := e
    have hj : j = h := Sum.inr.inj hm
    subst h
    exact ⟨⟨w.val, mem_filter.mpr ⟨w.property,hv'⟩⟩,rfl⟩

/-- Construct the coarse bit from the global and return-interval word counts,
using the grid and the degree range of the preprint. -/
theorem firstBit_of_counted_words {k s : ℕ} {C : ℝ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hsk : s < k) (hC : 0 ≤ C) (hL : 1600 ≤ log (k:ℝ))
    (hbig : 16*(16+C) ≤ log 2*(log k)^5) (had : (s:ℝ) ≤ (k:ℝ)^(1/4:ℝ)/(log k)^5)
    (hf : 0 < gridWidth k s)
    (hglobal : ∀ v (m : Fin (s+1)),
      ((((globalFamily k s (eventDimension k s) (gridWidth k s) hf).filter
        (fun w => v ∈ univ.image w ∧ firstCollisionDim s w = m.val)).card : ℝ) ≤
        exp ((eventDimension k s:ℝ)*m*log (gridWidth k s) + C*(eventDimension k s)*((s:ℝ)+1)^3*log k)))
    (hlocal : ∀ v (h : Fin k),
      ((((returnFamily s (returnCutoff k s) (eventDimension k s) (gridWidth k s) hf h.val).filter
        (fun w => v ∈ univ.image w)).card : ℝ) ≤ exp (C*((s:ℝ)+1)^2*eventDimension k s*log h.val))) :
    ∃ bit, ForcesShortReturns k s (gridWidth k s) (eventDimension k s) (returnCutoff k s) hf bit := by
  let A : Fin (s+1) ⊕ Fin k → ℝ := Sum.elim
    (fun m => (eventDimension k s:ℝ)*m*log (gridWidth k s) + C*(eventDimension k s)*((s:ℝ)+1)^3*log k)
    (fun h => C*((s:ℝ)+1)^2*eventDimension k s*log h.val)
  let E := FirstEvent k s (returnCutoff k s) (eventDimension k s) (gridWidth k s) hf
  have hbas : ∀ e : E, A (firstKind e) ≤ log 2/8 * (firstEventSupport e).card ∧
      sqrt k ≤ ((firstEventSupport e).card:ℝ) := by
    intro e; cases e with
    | inl w =>
      exact global_support_budget hk hs hsk hC (by linarith) hbig had (globalFamily_support_mul w.property)
        (collision_dimension_visited w.val hs hsk)
    | inr e =>
      obtain ⟨h,w⟩ := e
      exact return_support_budget hk hs hC (by linarith) hbig (mem_filter.mp w.property).2.1 h.isLt.le
        (returnFamily_support_mul w.property)
  apply exists_first_coloring_of_load
  · intro e
    have h1 := (hbas e).2
    have hx := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
    have hz := Real.sqrt_nonneg (k:ℝ)
    have hkle := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ) by exact_mod_cast (show 0<k by omega))
    have four : (4:ℝ) ≤ sqrt k := by nlinarith only [hL,hx,hz,hkle]
    exact_mod_cast four.trans h1
  · intro v
    refine box_load_of_event_log_counts hL (event_class_card_le hsk.le (by omega))
      firstEventSupport firstKind A v ?_ (fun e _ => hbas e)
    intro q; cases q with
    | inl m => exact (Nat.cast_le.mpr (firstKind_global_count (H:=returnCutoff k s) v m)).trans (hglobal v m)
    | inr h => exact (Nat.cast_le.mpr (firstKind_local_count v h)).trans (hlocal v h)

end Erdos190Lower
