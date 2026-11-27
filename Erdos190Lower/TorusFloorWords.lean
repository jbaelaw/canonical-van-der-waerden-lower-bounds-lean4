import Erdos190Lower.BoxCount
import Erdos190Lower.BoxWords

namespace Erdos190Lower
open scoped BigOperators

/-- The half-open torus grid is read off from an ordinary floor by reduction
modulo F, also for negative evaluations. -/
theorem boxIndex_eq_floor_emod_toNat {F : ℕ} (hF : 0 < F) (x : ℝ) :
    boxIndex F x = (⌊(F:ℝ)*x⌋ % (F:ℤ)).toNat := by
  have hr : (0:ℝ) < F := by exact_mod_cast hF
  have hval : (F:ℝ)*Int.fract x = (F:ℝ)*x - (((F:ℤ)*⌊x⌋ : ℤ):ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  have hf : ⌊(F:ℝ)*Int.fract x⌋ = ⌊(F:ℝ)*x⌋ - (F:ℤ)*⌊x⌋ := by
    rw [hval, Int.floor_sub_intCast]
  have hn : 0 ≤ ⌊(F:ℝ)*Int.fract x⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hr.le (Int.fract_nonneg _))
  have hl : ⌊(F:ℝ)*Int.fract x⌋ < (F:ℤ) := by
    apply Int.floor_lt.mpr
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hr
  have hmod := Int.emod_eq_of_lt hn hl
  rw [hf, Int.sub_mul_emod_self_left] at hmod
  rw [boxIndex, ← Int.floor_toNat, hmod, hf]

/-- Quantized scalar polynomial words that lie in fixed integer windows.
The output symbols may be any deterministic function of the floors, so this
covers reduction modulo the torus grid as well. -/
theorem decodedFloorWords_card_le {ι C : Type*} [Fintype ι] (s : ℕ) (F : ℝ) (t : ι → ℝ)
    (R : ι → Finset ℤ) (decode : ι → ℤ → C) (W : Finset (ι → C))
    (hw : ∀ w ∈ W, ∃ p : Polynomial ℝ, p.natDegree ≤ s ∧
      ∀ i, ⌊F*p.eval (t i)⌋ ∈ R i ∧ w i = decode i ⌊F*p.eval (t i)⌋) :
    W.card ≤ (s+2) * ((∑ i, (R i).card)+1)^(s+1) := by
  classical
  let f (u : (i:ι) → R i) : ι → C := fun i => decode i (u i)
  let A := floorWordFamily (fun i => gridEvaluation s F (t i)) (fun _ => 0) R
  have hsub : W ⊆ A.image f := by
    intro w h
    obtain ⟨p, hp, hr⟩ := hw w h
    let u (i:ι) : R i := ⟨_, (hr i).1⟩
    refine Finset.mem_image.mpr ⟨u, ?_, funext (fun i => (hr i).2.symm)⟩
    apply (mem_floorWordFamily _ _ _ _).mpr
    refine ⟨fun j => p.coeff j.val, fun i => ?_⟩
    dsimp [u]
    rw [gridEvaluation_apply, add_zero, Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j * (t i)^j),
      ← p.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    (polynomialFloorWords_card_le s F t R)

/-- The count applies in particular to the half-open boxes on the circle. -/
theorem box_word_family_card_le {ι : Type*} [Fintype ι] (s F : ℕ) (hF : 0 < F) (t : ι → ℝ)
    (R : ι → Finset ℤ) (W : Finset (ι → Fin F))
    (hw : ∀ w ∈ W, ∃ p : Polynomial ℝ, p.natDegree ≤ s ∧
      ∀ i, ⌊(F:ℝ)*p.eval (t i)⌋ ∈ R i ∧ (w i).val = boxIndex F (p.eval (t i))) :
    W.card ≤ (s+2) * ((∑ i, (R i).card)+1)^(s+1) := by
  let decode (_ : ι) (n : ℤ) : Fin F :=
    ⟨(n % (F:ℤ)).toNat, by
      have hh : (0:ℤ) < F := by exact_mod_cast hF
      have h₁ := Int.emod_nonneg n hh.ne'
      have h₂ := Int.emod_lt_of_pos n hh
      omega⟩
  apply decodedFloorWords_card_le s (F:ℝ) t R decode W
  intro w h
  obtain ⟨p,hp,hr⟩ := hw w h
  exact ⟨p,hp,fun i => ⟨(hr i).1, Fin.ext ((hr i).2.trans (boxIndex_eq_floor_emod_toNat hF _))⟩⟩

end Erdos190Lower
