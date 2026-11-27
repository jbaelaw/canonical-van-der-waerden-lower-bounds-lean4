import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos190Lower

/-- Only progressions with all k sample values in the finite interval count. -/
def Avoids {α : Type*} (k s N : ℕ) (c : Fin N → α) : Prop :=
  ∀ (p : Polynomial ℝ) (x : Fin k → Fin N), 0 < p.natDegree → p.natDegree ≤ s →
    (∀ i, p.eval (i.val : ℝ) = (x i).val) → ¬ ∀ i j, c (x i) = c (x j)

end Erdos190Lower
