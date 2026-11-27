import Erdos190Lower.TorusFloorWords
import Erdos190Lower.BoxCoefficients

/-! # Covering torus box words by coefficient codes -/

namespace Erdos190Lower
open scoped BigOperators
open Finset

/-- Each code fiber projects onto D scalar word families. Pairwise variation
at most R in the unwrapped, scaled sample places each floor in a window of
2R+1 integers, even when the window crosses a multiple of the grid size. -/
theorem word_cover_card_le {k s D F R : ℕ} {C : Type*} [Fintype C]
    (hF : 0 < F) (W : Finset (Fin k → Fin D → Fin F)) (c : W → C)
    (p : W → Fin D → Polynomial ℝ)
    (hdeg : ∀ w i, (p w i).natDegree ≤ s)
    (hword : ∀ w (j : Fin k) (i : Fin D),
      (w.val j i).val = boxIndex F ((p w i).eval (j.val:ℝ)))
    (hwin : ∀ w v, c w = c v → ∀ (j : Fin k) (i : Fin D),
      |(F:ℝ) * ((p w i).eval (j.val:ℝ) - (p v i).eval (j.val:ℝ))| ≤ (R:ℝ)) :
    W.card ≤ Fintype.card C * ((s+2)*(k*(2*R+1)+1)^(s+1))^D := by
  classical
  let N := (s+2)*(k*(2*R+1)+1)^(s+1)
  have each (q : C) : Fintype.card {w : W // c w = q} ≤ N^D := by
    let S := {w : W // c w = q}
    by_cases empty : IsEmpty S
    · let _ := empty
      change Fintype.card S ≤ _
      simp
    obtain ⟨v⟩ : Nonempty S := not_isEmpty_iff.mp empty
    let P (i : Fin D) (w : S) (j : Fin k) := w.val.val j i
    let X (i : Fin D) : Finset (Fin k → Fin F) := Finset.univ.image (P i)
    have hX (i : Fin D) : (X i).card ≤ N := by
      let windows (j : Fin k) := floorWindow ⌊(F:ℝ)*(p v.val i).eval (j.val:ℝ)⌋ R
      have hh := box_word_family_card_le s F hF (fun j : Fin k => (j.val:ℝ)) windows (X i) (by
        intro z hz
        obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
        refine ⟨p w.val i, hdeg _ _, fun j => ⟨?_,hword _ _ _⟩⟩
        apply floor_mem_window
        simpa only [mul_sub] using hwin w.val v.val (w.property.trans v.property.symm) j i)
      simpa [windows,N] using hh
    let f (w : S) (i : Fin D) : X i :=
      ⟨P i w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
    have inj : Function.Injective f := by
      intro w v eq
      apply Subtype.ext
      apply Subtype.ext
      funext j i
      exact congrFun (congrArg Subtype.val (congrFun eq i)) j
    calc
      Fintype.card S ≤ Fintype.card ((i : Fin D) → X i) := Fintype.card_le_of_injective f inj
      _ = ∏ i, (X i).card := by simp [Fintype.card_pi]
      _ ≤ ∏ _i : Fin D, N := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hX i)
      _ = N^D := by simp
  have eq := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  rw [Fintype.card_sigma, Fintype.card_coe] at eq
  rw [← eq]
  exact (Finset.sum_le_sum (fun q _ => each q)).trans (by simp [N])

end Erdos190Lower
