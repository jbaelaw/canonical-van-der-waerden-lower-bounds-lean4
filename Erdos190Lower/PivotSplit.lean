import Erdos190Lower.BoxCoefficients
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin

open Matrix Finset
open scoped BigOperators Matrix

namespace Erdos190Lower

/-- Complete a list of pivot indices by enumerating its complement. -/
noncomputable def pivotCompletion {r m s : ℕ} (e : Fin r ↪ Fin s) (h : r+m=s) :
    (Fin r ⊕ Fin m) ≃ Fin s := by
  classical
  let S := Set.range e
  let E : Fin r ≃ S := Equiv.ofInjective e e.injective
  have hc : Fintype.card (↥Sᶜ) = m := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr E]
    simp only [Fintype.card_fin]; omega
  exact (E.sumCongr (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.Set.sumCompl S)

@[simp] theorem pivotCompletion_inl {r m s : ℕ} (e : Fin r ↪ Fin s) (h : r+m=s) (i : Fin r) :
    pivotCompletion e h (Sum.inl i) = e i := by classical rfl

/-- The remaining `m` nonpivot coordinates. -/
noncomputable def freeColumns {r m s : ℕ} (e : Fin r ↪ Fin s) (h : r+m=s) : Fin m ↪ Fin s :=
  ⟨fun i => pivotCompletion e h (Sum.inr i), (pivotCompletion e h).injective.comp Sum.inr_injective⟩

@[simp] theorem pivotCompletion_inr {r m s : ℕ} (e : Fin r ↪ Fin s) (h : r+m=s) (i : Fin m) :
    pivotCompletion e h (Sum.inr i) = freeColumns e h i := rfl

theorem sum_split_pivots {r m s : ℕ} {G : Type*} [AddCommMonoid G]
    (e : Fin r ↪ Fin s) (h : r+m=s) (f : Fin s → G) :
    ∑ j, f j = (∑ i, f (e i)) + ∑ i, f (freeColumns e h i) := by
  rw [← (pivotCompletion e h).sum_comp f, Fintype.sum_sum_type]
  simp only [pivotCompletion_inl,pivotCompletion_inr]

theorem selected_rows_mulVec {r m s : ℕ} {ι : Type*} (U : Matrix ι (Fin s) ℝ)
    (e : Fin r ↪ Fin s) (h : r+m=s) (v : Fin s → ℝ) :
    U *ᵥ v = (U.submatrix id e) *ᵥ (v ∘ e) +
      (U.submatrix id (freeColumns e h)) *ᵥ (v ∘ freeColumns e h) := by
  funext i
  exact sum_split_pivots e h (fun j => U i j * v j)

/-- A fixed full-rank minor controls every coefficient change for two vectors
with the same rounded return vector and the same free-coordinate bins. -/
theorem coefficient_box_diameter {r m s : ℕ} (U : Matrix (Fin r) (Fin s) ℤ)
    (e : Fin r ↪ Fin s) (h : r+m=s) (hdet : (U.submatrix id e).det ≠ 0)
    {H δ : ℝ} (hH : 1 ≤ H) (hU : ∀ i j, |(U i j : ℝ)| ≤ H)
    (v v' : Fin s → ℝ) (z : Fin r → ℤ)
    (hv : ∀ i, |(U.map (Int.cast : ℤ → ℝ) *ᵥ v) i - z i| ≤ δ)
    (hv' : ∀ i, |(U.map (Int.cast : ℤ → ℝ) *ᵥ v') i - z i| ≤ δ)
    (hf : ∀ j, |v (freeColumns e h j) - v' (freeColumns e h j)| ≤ δ) (j : Fin s) :
    |v j - v' j| ≤ max δ (r * ((r.factorial * H^r) * ((2+m*H)*δ))) := by
  let A := U.submatrix id e
  let B := (U.map (Int.cast : ℤ → ℝ)).submatrix id (freeColumns e h)
  have h1 (v₀ : Fin s → ℝ) (i : Fin r) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ (v₀ ∘ e)) i + (B *ᵥ (v₀ ∘ freeColumns e h)) i =
      (U.map (Int.cast : ℤ → ℝ) *ᵥ v₀) i := congrFun (selected_rows_mulVec (U.map (Int.cast : ℤ → ℝ)) e h v₀).symm i
  obtain ⟨u, rfl⟩ := (pivotCompletion e h).surjective j
  cases u with
  | inr i => exact (hf i).trans (le_max_left ..)
  | inl i =>
    exact (rounded_pivot_bound A hdet B hH (fun u j => hU u (e j))
      (fun u j => hU u (freeColumns e h j)) (v ∘ e) (v' ∘ e)
      (v ∘ freeColumns e h) (v' ∘ freeColumns e h) z hf
      (fun u => by rw [h1]; exact hv u) (fun u => by rw [h1]; exact hv' u) i).trans
      (le_max_right ..)

end Erdos190Lower
