import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Erdos190Lower
open Finset
open scoped Classical

private noncomputable def monochromaticAt {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (u : Bool) :
    Finset (X → Bool) := univ.filter (fun c => ∀ j ∈ S, c j = u)

private theorem monochromaticAt_card {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (u : Bool) :
    (monochromaticAt S u).card ≤ 2 ^ (Fintype.card X-S.card) := by
  classical
  let restrict (c : monochromaticAt S u) (j : ↑(Sᶜ)) := c.val j.val
  have h : Function.Injective restrict := by
    intro c d hcd
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · exact ((mem_filter.mp c.property).2 j hj).trans ((mem_filter.mp d.property).2 j hj).symm
    · exact congrFun hcd (⟨j, mem_compl.mpr hj⟩ : ↑(Sᶜ))
  simpa [Finset.card_compl] using Fintype.card_le_of_injective restrict h

/-- A single bit splits all words with at least b distinct letters if the
total number of words, times two, is strictly smaller than 2^b. -/
theorem exists_bit_avoiding_large_words {X : Type*} [Fintype X] [DecidableEq X]
    {k b : ℕ} (W : Finset (Fin k → X)) (hk : 0<k) (hcount : W.card*2 < 2^b) :
    ∃ c : X → Bool, ∀ w ∈ W, (∀ i j, c (w i) = c (w j)) → (univ.image w).card < b := by
  classical
  let V := W.filter fun x => b ≤ (univ.image x).card
  let E (x : Fin k → X) := (univ : Finset Bool).biUnion (monochromaticAt (univ.image x))
  by_cases hM : b ≤ Fintype.card X
  · have he (x) (hx : x ∈ V) : (E x).card ≤ 2 * 2^(Fintype.card X-b) := by
      have hb' := (mem_filter.mp hx).2
      calc
        _ ≤ ∑ u : Bool, (monochromaticAt (univ.image x) u).card := card_biUnion_le
        _ ≤ ∑ _u : Bool, 2^(Fintype.card X-b) := sum_le_sum fun u _ =>
          (monochromaticAt_card _ u).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ = _ := by simp
    have hlt : (V.biUnion E).card < (univ : Finset (X → Bool)).card := by
      calc
        _ ≤ ∑ x ∈ V, (E x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ V, 2*2^(Fintype.card X-b) := sum_le_sum he
        _ = V.card * (2 * 2^(Fintype.card X-b)) := by simp
        _ ≤ W.card * (2 * 2^(Fintype.card X-b)) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
        _ < 2^b * 2^(Fintype.card X-b) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hcount (by positivity)
        _ = _ := by rw [← pow_add]; simp [Nat.add_sub_of_le hM]
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨c, fun x hx hm => ?_⟩
    by_contra! h
    apply hc
    refine mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx,h⟩, ?_⟩
    let i : Fin k := ⟨0, hk⟩
    refine mem_biUnion.mpr ⟨c (x i), mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro j hj
    obtain ⟨t, _, rfl⟩ := mem_image.mp hj
    exact hm t i
  · exact ⟨fun _ => false, fun w _ _ => lt_of_le_of_lt (Finset.card_le_univ _) (by omega)⟩

end Erdos190Lower
