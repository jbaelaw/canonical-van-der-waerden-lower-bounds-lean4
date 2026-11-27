import Erdos190Lower.Definitions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace Erdos190Lower

/-- Index of the half-open cell occupied by the point x modulo one. -/
noncomputable def boxIndex (F : ℕ) (x : ℝ) : ℕ := ⌊(F : ℝ) * Int.fract x⌋₊

theorem boxIndex_lt {F : ℕ} (hF : 0 < F) (x : ℝ) : boxIndex F x < F := by
  apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg F) (Int.fract_nonneg x))).mpr
  have hf : (0 : ℝ) < F := by exact_mod_cast hF
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hf

noncomputable def wordOf {D : ℕ} (k F : ℕ) (hF : 0 < F) (p : Fin D → Polynomial ℝ) :
    Fin k → Fin D → Fin F := fun j i =>
  ⟨boxIndex F ((p i).eval (j.val : ℝ)), boxIndex_lt hF _⟩

def IsBoxWord {k F D : ℕ} (s : ℕ) (hf : 0 < F) (w : Fin k → Fin D → Fin F) : Prop :=
  ∃ p : Fin D → Polynomial ℝ, (∀ i, (p i).natDegree ≤ s) ∧ w = wordOf k F hf p

noncomputable def returnCutoff (k s : ℕ) : ℕ := ⌈(s+1 : ℕ) * Real.sqrt k⌉₊
noncomputable def gridWidth (k s : ℕ) : ℕ := 64*(s+1)*(returnCutoff k s).factorial*(2*k)^(s+1)

end Erdos190Lower
