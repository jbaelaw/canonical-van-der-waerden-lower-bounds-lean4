import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace Erdos190Lower
open Finset
open scoped Classical

/-- Both endpoints belong to one set of precisely s+1 visits to a common box. -/
def ReturnWindow {B : Type*} {k : ℕ} (w : Fin k → B) (s : ℕ) (a z : Fin k) : Prop :=
  ∃ S : Finset (Fin k), S.card = s+1 ∧ a ∈ S ∧ z ∈ S ∧
    ∀ j ∈ S, a ≤ j ∧ j ≤ z ∧ w j = w a

/-- Each box occurs at most s times in the half-open prefix [a,z). -/
def SparsePrefix {B : Type*} {k : ℕ} (w : Fin k → B) (s : ℕ) (a z : Fin k) : Prop :=
  ∀ β, (univ.filter (fun j => a ≤ j ∧ j < z ∧ w j = β)).card ≤ s

private theorem window_from_fiber {B : Type*} {k s : ℕ} (w : Fin k → B)
    {A : Finset (Fin k)} {β : B} (hA : s < A.card) (hc : ∀ i ∈ A, w i = β) :
    ∃ a ∈ A, ∃ z ∈ A, ReturnWindow w s a z := by
  classical
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hA
  have hn : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hn
  let z := S.max' hn
  have ha : a ∈ S := S.min'_mem hn
  have hz : z ∈ S := S.max'_mem hn
  exact ⟨a, hsub ha, z, hsub hz, S, hcard, ha, hz, fun j hj =>
    ⟨S.min'_le _ hj, S.le_max' _ hj, (hc _ (hsub hj)).trans (hc _ (hsub ha)).symm⟩⟩

/-- A word with a repeated box admits a shortest return. All fibers in the
half-open prefix of a shortest return have size at most s. -/
theorem exists_sparse_return {B : Type*} {k s : ℕ} (w : Fin k → B)
    (he : ∃ β, s < (univ.filter (fun j => w j = β)).card) :
    ∃ a z, ReturnWindow w s a z ∧ SparsePrefix w s a z := by
  classical
  obtain ⟨β, hβ⟩ := he
  obtain ⟨a, _, z, _, hw⟩ := window_from_fiber w hβ (fun _ h => (mem_filter.mp h).2)
  let P (h : ℕ) := ∃ a z : Fin k, z.val-a.val = h ∧ ReturnWindow w s a z
  have hex : ∃ h, P h := ⟨_,a,z,rfl,hw⟩
  obtain ⟨a', z', hspan, hw'⟩ := Nat.find_spec hex
  refine ⟨a', z', hw', ?_⟩
  intro b
  by_contra! hbad
  obtain ⟨l, hl, u, hu, hwu⟩ := window_from_fiber w hbad (fun _ h => (mem_filter.mp h).2.2.2)
  have hlow := (mem_filter.mp hl).2.1
  have hupp := (mem_filter.mp hu).2.2.1
  have hle : l ≤ u := by
    obtain ⟨S, _, _, hu', hh⟩ := hwu
    exact (hh _ hu').1
  have hmin := Nat.find_min' hex (show P (u.val-l.val) from ⟨l,u,rfl,hwu⟩)
  change a'.val ≤ l.val at hlow
  change u.val < z'.val at hupp
  change l.val ≤ u.val at hle
  omega

/-- Avoiding the global sparse-word events and the long return-prefix events
forces a short return on every monochromatic word. -/
theorem short_return_of_event_avoidance {B C : Type*} {k s H : ℕ} (w : Fin k → B) (bit : B → C)
    (hg : (∀ β, (univ.filter (fun j => w j = β)).card ≤ s) → ¬ ∀ i j, bit (w i) = bit (w j))
    (hl : ∀ a z : Fin k, H < z.val-a.val → ReturnWindow w s a z → SparsePrefix w s a z →
      ¬ ∀ i j : Fin k, a ≤ i → i < z → a ≤ j → j < z → bit (w i) = bit (w j))
    (hmono : ∀ i j, bit (w i) = bit (w j)) :
    ∃ a z : Fin k, z.val-a.val ≤ H ∧ ReturnWindow w s a z ∧ SparsePrefix w s a z := by
  classical
  have he : ∃ β, s < (univ.filter (fun j => w j = β)).card := by
    by_contra! hn
    exact hg hn hmono
  obtain ⟨a,z,hw,hp⟩ := exists_sparse_return w he
  refine ⟨a,z,?_,hw,hp⟩
  by_contra! hH
  exact hl a z hH hw hp fun i j _ _ _ _ => hmono i j

/-- Shift a short return to the natural nodes used by Lagrange interpolation.
The integer evaluation coordinate at an arbitrary original time may be negative. -/
theorem ReturnWindow.shiftedNodes {B : Type*} {k s H : ℕ} {w : Fin k → B}
    {a z : Fin k} (h : ReturnWindow w s a z) (hH : z.val-a.val ≤ H) :
    ∃ S : Finset ℕ, S.card = s+1 ∧ 0 ∈ S ∧ z.val-a.val ∈ S ∧
      ∀ i ∈ S, i ≤ H ∧ ∃ t : Fin k, t.val = a.val+i ∧ w t = w a := by
  obtain ⟨T,hc,ha,hz,ht⟩ := h
  let f := fun j : Fin k => j.val-a.val
  have hi : Set.InjOn f T := by
    intro x hx y hy hxy
    have l₁ : a.val ≤ x.val := (ht x hx).1
    have l₂ : a.val ≤ y.val := (ht y hy).1
    change x.val-a.val = y.val-a.val at hxy
    apply Fin.ext
    omega
  refine ⟨T.image f, (card_image_of_injOn hi).trans hc, ?_, mem_image_of_mem f hz, ?_⟩
  · simpa [f] using mem_image_of_mem f ha
  · intro i hmem
    obtain ⟨t, ht', rfl⟩ := mem_image.mp hmem
    have h1 : a.val ≤ t.val := (ht t ht').1
    have h2 : t.val ≤ z.val := (ht t ht').2.1
    refine ⟨?_,t,?_,(ht t ht').2.2⟩ <;> dsimp [f] <;> omega

end Erdos190Lower
