import Erdos190Lower.FirstFamilies
import Erdos190Lower.LocalLemma
import Erdos190Lower.BitProperties

namespace Erdos190Lower
open Finset
open scoped Classical

/-- A bit splitting all supports of the two event families forces a short
return on every realizable word on which that bit is constant. -/
theorem forcesShortReturns_of_event_splitting {k s H D F : ℕ} {hf : 0 < F}
    {bit : (Fin D → Fin F) → Bool}
    (split : ∀ e : FirstEvent k s H D F hf, ∃ u ∈ firstEventSupport e,
      ∃ v ∈ firstEventSupport e, bit u ≠ bit v) :
    ForcesShortReturns k s F D H hf bit := by
  classical
  intro w hw hm
  have hg (hlight : ∀ β,(univ.filter (fun j => w j = β)).card ≤ s) :
      ¬ ∀ i j, bit (w i) = bit (w j) := by
    let e : FirstEvent k s H D F hf :=
      Sum.inl ⟨w, mem_filter.mpr ⟨mem_univ _,hw,hlight⟩⟩
    obtain ⟨u,hu,v,hv,huv⟩ := split e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact fun h => huv (h i j)
  have hl (a z : Fin k) (hlong : H < z.val-a.val) (hr : ReturnWindow w s a z)
      (hsparse : SparsePrefix w s a z) :
      ¬ ∀ i j : Fin k, a ≤ i → i < z → a ≤ j → j < z → bit (w i) = bit (w j) := by
    intro hmono
    have haz : a < z := by change a.val < z.val; omega
    let h : Fin k := ⟨z.val-a.val, by have := z.isLt; omega⟩
    let v := w ∘ segmentIndex haz.le
    have hmemb : v ∈ returnFamily s H D F hf h.val := mem_filter.mpr
      ⟨mem_univ _, hlong, hw.segment haz.le, hr.segment haz.le, hsparse.segment haz.le⟩
    let e : FirstEvent k s H D F hf := .inr ⟨h,v,hmemb⟩
    obtain ⟨x,hx,y,hy,hne⟩ := split e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have same (t : Fin (h.val+1)) : bit (v t) = bit (w a) := by
      let f := segmentIndex haz.le
      change bit (w (f t)) = bit (w a)
      have lt : a ≤ f t := by change a.val ≤ a.val+t.val; omega
      have ut : f t ≤ z := by
        have h1 : a.val < z.val := haz
        have h2 : t.val < z.val-a.val+1 := t.isLt
        change a.val+t.val ≤ z.val; omega
      rcases lt_or_eq_of_le ut with hh|hh
      · exact hmono _ _ lt hh le_rfl haz
      · obtain ⟨S, _, _, hz, hs'⟩ := hr
        rw [hh, (hs' z hz).2.2]
    exact hne ((same i).trans (same j).symm)
  obtain ⟨a,z,hh,hr,_⟩ := short_return_of_event_avoidance w bit (fun light => hg (fun β => by
    rw [← Finset.filter_congr_decidable univ (fun j => w j = β) (fun j => Classical.propDecidable (w j = β))]
    exact light β)) hl hm
  exact ⟨a,z,hh,hr⟩

/-- The coarse bit is obtained by a single asymmetric local lemma for the
actual length-k and return-prefix box events. -/
theorem exists_first_coloring_of_load {k s H D F : ℕ} {hf : 0<F}
    (hsize : ∀ e : FirstEvent k s H D F hf, 4 ≤ (firstEventSupport e).card)
    (hload : ∀ β, ∑ e ∈ univ.filter (fun e : FirstEvent k s H D F hf => β ∈ firstEventSupport e),
      boxWeight (firstEventSupport e).card ≤ Real.log 2 / 8) :
    ∃ bit, ForcesShortReturns k s F D H hf bit := by
  obtain ⟨bit,hs⟩ := exists_splitting_box_coloring firstEventSupport hsize hload
  exact ⟨bit,forcesShortReturns_of_event_splitting hs⟩

end Erdos190Lower
