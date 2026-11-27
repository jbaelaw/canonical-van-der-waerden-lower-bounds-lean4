import Erdos190Lower.BoxWords
import Erdos190Lower.ShortReturn

/-! The two families of bad events for the coarse box partition. Each local
event is indexed by its translated word, independently of where it occurs. -/
namespace Erdos190Lower
open Finset Polynomial
open scoped Classical

noncomputable def globalFamily (k s D F : ℕ) (hf : 0<F) :
    Finset (Fin k → Fin D → Fin F) :=
  univ.filter fun w => IsBoxWord s hf w ∧ ∀ β, (univ.filter (fun i => w i = β)).card ≤ s

noncomputable def returnFamily (s H D F : ℕ) (hf : 0<F) (h : ℕ) :
    Finset (Fin (h+1) → Fin D → Fin F) :=
  univ.filter fun w => H < h ∧ IsBoxWord s hf w ∧
    ReturnWindow w s 0 (Fin.last h) ∧ SparsePrefix w s 0 (Fin.last h)

abbrev FirstEvent (k s H D F : ℕ) (hf : 0<F) :=
  (↑(globalFamily k s D F hf)) ⊕ (Σ h : Fin k, ↑(returnFamily s H D F hf h.val))

noncomputable def firstEventSupport {k s H D F : ℕ} {hf : 0<F} :
    FirstEvent k s H D F hf → Finset (Fin D → Fin F)
  | .inl v => univ.image v.val
  | .inr ⟨_,v⟩ => univ.image v.val

def segmentIndex {k : ℕ} {a z : Fin k} (haz : a ≤ z) :
    Fin (z.val-a.val+1) ↪ Fin k where
  toFun j := ⟨a.val+j.val, by have H := j.isLt; have := z.isLt; change a.val ≤ z.val at haz; omega⟩
  inj' := by intro x y h; apply Fin.ext; have eq := congrArg Fin.val h; exact Nat.add_left_cancel eq

@[simp] theorem segmentIndex_zero {k : ℕ} {a z : Fin k} (haz : a ≤ z) :
    segmentIndex haz 0 = a := by apply Fin.ext; change a.val+0=a.val; omega
@[simp] theorem segmentIndex_last {k : ℕ} {a z : Fin k} (haz : a ≤ z) :
    segmentIndex haz (Fin.last (z.val-a.val)) = z := by
  apply Fin.ext; change a.val + (z.val-a.val) = z.val; change a.val ≤ z.val at haz; omega

theorem segmentIndex_surjOn {k : ℕ} {a z j : Fin k} (haz : a ≤ z) (ha : a ≤ j) (hz : j ≤ z) :
    ∃ i, segmentIndex haz i = j := by
  change a.val ≤ j.val at ha; change j.val ≤ z.val at hz
  refine ⟨⟨j.val-a.val, by omega⟩, Fin.ext ?_⟩
  change a.val+(j.val-a.val)=j.val; omega

theorem IsBoxWord.segment {k s D F : ℕ} {hf : 0<F} {w : Fin k → Fin D → Fin F}
    (hw : IsBoxWord s hf w) {a z : Fin k} (haz : a ≤ z) :
    IsBoxWord s hf (w ∘ segmentIndex haz) := by
  obtain ⟨p, hd, rfl⟩ := hw
  refine ⟨fun i => (p i).comp (X + C (a.val:ℝ)), fun i => natDegree_comp_le.trans ?_, ?_⟩
  · rw [natDegree_X_add_C, mul_one]; exact hd i
  · funext j i
    apply Fin.ext
    change boxIndex F ((p i).eval ((a.val+j.val:ℕ):ℝ)) = boxIndex F (((p i).comp (X+C (a.val:ℝ))).eval (j.val:ℝ))
    simp [eval_comp, add_comm]

theorem ReturnWindow.segment {B : Type*} {k s : ℕ} {w : Fin k → B} {a z : Fin k}
    (haz : a ≤ z) (hw : ReturnWindow w s a z) :
    ReturnWindow (w ∘ segmentIndex haz) s 0 (Fin.last (z.val-a.val)) := by
  classical
  obtain ⟨S,hc,ha,hz,hh⟩ := hw
  let f := segmentIndex haz
  let T := univ.filter (fun i => f i ∈ S)
  have eq : T.image f = S := by
    apply Finset.ext; intro j
    constructor
    · intro hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,rfl⟩ := segmentIndex_surjOn haz (hh j hj).1 (hh j hj).2.1
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rw [← hc, ← eq, card_image_of_injective _ f.injective]
  · exact mem_filter.mpr ⟨mem_univ _, by simpa [f] using ha⟩
  · exact mem_filter.mpr ⟨mem_univ _, by simpa [f] using hz⟩
  · intro j hj
    refine ⟨Fin.zero_le _, Fin.le_last _, ?_⟩
    simpa [Function.comp_def] using (hh _ (mem_filter.mp hj).2).2.2

theorem SparsePrefix.segment {B : Type*} {k s : ℕ} {w : Fin k → B} {a z : Fin k}
    (haz : a ≤ z) (hs : SparsePrefix w s a z) :
    SparsePrefix (w ∘ segmentIndex haz) s 0 (Fin.last (z.val-a.val)) := by
  classical
  intro β
  apply le_trans _ (hs β)
  apply card_le_card_of_injOn (segmentIndex haz) _ (segmentIndex haz).injective.injOn
  intro j hj
  have h := (mem_filter.mp hj).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,?_,h.2.2⟩
  · change a.val ≤ a.val+j.val; omega
  · have h' : j.val < z.val-a.val := h.2.1
    change a.val ≤ z.val at haz
    change a.val+j.val < z.val; omega

end Erdos190Lower
