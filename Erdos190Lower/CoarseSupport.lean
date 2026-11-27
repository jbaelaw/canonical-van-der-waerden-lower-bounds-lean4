import Erdos190Lower.FirstFamilies
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace Erdos190Lower
open Finset

private theorem card_le_wordSupport_mul {α β : Type*} [Fintype α] [DecidableEq β]
    (w : α → β) (A : Finset α) (s : ℕ)
    (hs : ∀ b, (A.filter fun i ↦ w i = b).card ≤ s) : A.card ≤ (univ.image w).card*s := by
  calc
    _ = ∑ b ∈ univ.image w, (A.filter fun i ↦ w i = b).card :=
      card_eq_sum_card_fiberwise fun i _ ↦ mem_image_of_mem w (mem_univ i)
    _ ≤ ∑ _b ∈ univ.image w, s := sum_le_sum fun b _ ↦ hs b
    _ = _ := by simp

theorem globalFamily_support_mul {k s D F : ℕ} {hf : 0 < F} {w : Fin k → Fin D → Fin F}
    (hw : w ∈ globalFamily k s D F hf) : k ≤ (univ.image w).card*s := by
  classical
  have h := (mem_filter.mp hw).2.2
  simpa using card_le_wordSupport_mul w univ s h

theorem returnFamily_support_mul {h s H D F : ℕ} {hf : 0 < F} {w : Fin (h+1) → Fin D → Fin F}
    (hw : w ∈ returnFamily s H D F hf h) : h ≤ (univ.image w).card*s := by
  classical
  have sparse := (mem_filter.mp hw).2.2.2.2
  have clip (β) : ((Iio (Fin.last h)).filter fun i ↦ w i = β).card ≤ s := by
    apply le_trans _ (sparse β)
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_Iio] at hi
    simpa only [mem_filter, mem_univ, true_and, Fin.zero_le] using hi
  simpa [Fin.card_Iio] using card_le_wordSupport_mul w (Iio (Fin.last h)) s clip

end Erdos190Lower
