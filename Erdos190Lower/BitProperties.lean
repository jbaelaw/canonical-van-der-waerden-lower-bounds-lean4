import Erdos190Lower.BoxWords
import Erdos190Lower.ShortReturn
import Erdos190Lower.ShiftedLift

namespace Erdos190Lower

/-- Every monochromatic realizable torus word has s+1 visits in a short window. -/
def ForcesShortReturns (k s F D H : ℕ) (hF : 0 < F) (bit : (Fin D → Fin F) → Bool) : Prop :=
  ∀ w : Fin k → Fin D → Fin F, IsBoxWord s hF w →
    (∀ i j, bit (w i) = bit (w j)) →
    ∃ a z, z.val-a.val ≤ H ∧ ReturnWindow w s a z

/-- The fine bit turns a small-oscillation polynomial lift of each shifted
coordinate into a lift taking the canonical fractional representatives. -/
def FineUnwraps {k s q D l : ℕ} (τ : ℝ) (bit : Fin (q^D) → Bool) : Prop :=
  ∀ (p : Polynomial ℝ) (x : Fin k → Fin (q^D)), 0 < p.natDegree → p.natDegree ≤ s →
    (∀ t, p.eval (t.val : ℝ) = (x t).val) → (∀ t u, bit (x t) = bit (x u)) →
    ∀ i : Fin D, (∃ g : Polynomial ℝ, g.natDegree ≤ s ∧
      (∀ t, Int.fract (g.eval (t.val:ℝ)) = shiftedCoord q l (x t).val (i.val+1) τ) ∧
      ∀ t u : Fin k, |g.eval (t.val:ℝ) - g.eval (u.val:ℝ)| < 1/8) →
    ∃ z : Polynomial ℝ, z.natDegree ≤ s ∧ ∀ t, z.eval (t.val:ℝ) = shiftedCoord q l (x t).val (i.val+1) τ
end Erdos190Lower
