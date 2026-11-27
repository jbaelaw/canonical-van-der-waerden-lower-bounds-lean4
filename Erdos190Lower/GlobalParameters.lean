import Erdos190Lower.GlobalWords
import Erdos190Lower.NormalizedOrbit
import Erdos190Lower.BoxCoefficients

namespace Erdos190Lower
open Polynomial Matrix Finset
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The integer coefficient matrix remaining once the colliding pairs are chosen. -/
def returnRows {k r : ℕ} (s : ℕ) (rows : Fin r → Fin k × Fin k) :
    Matrix (Fin r) (Fin s) ℤ := fun i l =>
  ((rows i).2.val : ℤ) ^ (l.val+1) - ((rows i).1.val : ℤ) ^ (l.val+1)

def higherCoeffs (s : ℕ) (p : ℝ[X]) : Fin s → ℝ := fun l => p.coeff (l.val+1)

theorem eval_eq_constant_add {s : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ s) (y : ℝ) :
    p.eval y = p.coeff 0 + ∑ l : Fin s, y ^ (l.val+1) * higherCoeffs s p l := by
  rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_succ]
  simp [higherCoeffs, mul_comm]

theorem returnRows_apply {k r s : ℕ} (rows : Fin r → Fin k × Fin k)
    (p : ℝ[X]) (hp : p.natDegree ≤ s) (i : Fin r) :
    ((returnRows s rows).map (Int.cast : ℤ → ℝ) *ᵥ higherCoeffs s p) i =
      p.eval ((rows i).2.val : ℝ) - p.eval ((rows i).1.val : ℝ) := by
  simp [Matrix.mulVec, dotProduct, returnRows, sub_mul, Finset.sum_sub_distrib,
    eval_eq_constant_add p hp]

theorem returnRows_abs {k r s : ℕ} (rows : Fin r → Fin k × Fin k)
    (i : Fin r) (l : Fin s) :
    |((returnRows s rows i l : ℤ) : ℝ)| ≤ (k:ℝ)^s := by
  have hbound (t : Fin k) : 0 ≤ (t.val:ℝ)^(l.val+1) ∧ (t.val:ℝ)^(l.val+1) ≤ (k:ℝ)^s := by
    refine ⟨by positivity, (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (t.val:ℝ) ≤ (k:ℝ) by exact_mod_cast t.isLt.le) _).trans ?_⟩
    apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by have ht := t.isLt; omega)) l.isLt
  simp only [returnRows, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
  have h₁ := hbound (rows i).1
  have h₂ := hbound (rows i).2
  rw [abs_le]
  constructor <;> linarith

/-- Tight cardinality-relevant code for all rounded rows of a normalized polynomial. -/
def integerReturns {k r : ℕ} (rows : Fin r → Fin k × Fin k) (p : ℝ[X]) (i : Fin r) : ℤ :=
  ⌊p.eval ((rows i).2.val : ℝ)⌋ - ⌊p.eval ((rows i).1.val : ℝ)⌋

theorem integerReturns_bound {k r s : ℕ} (rows : Fin r → Fin k × Fin k) (p : ℝ[X]) (i : Fin r) :
    |integerReturns rows (reducedPoly s p) i| ≤ ((s+1)*k^s : ℕ) := by
  have hf (t : Fin k) : 0 ≤ ⌊(reducedPoly s p).eval (t.val:ℝ)⌋ ∧
      ⌊(reducedPoly s p).eval (t.val:ℝ)⌋ ≤ (((s+1)*k^s : ℕ) : ℤ) := by
    obtain ⟨h, h'⟩ := eval_reducedPoly_bounds s k p t
    refine ⟨Int.floor_nonneg.mpr h, ?_⟩
    have hu : (⌊(reducedPoly s p).eval (t.val:ℝ)⌋ : ℝ) ≤ (((s+1)*k^s : ℕ) : ℝ) :=
      (Int.floor_le _).trans (by exact_mod_cast h')
    exact_mod_cast hu
  have hu := hf (rows i).1
  have hv := hf (rows i).2
  unfold integerReturns
  rw [abs_le]; omega

theorem row_residual {k r s F : ℕ} (hF : 0<F) (rows : Fin r → Fin k × Fin k)
    (p : ℝ[X]) (hp : p.natDegree ≤ s)
    (hrows : ∀ i, boxIndex F (p.eval ((rows i).2.val:ℝ)) =
      boxIndex F (p.eval ((rows i).1.val:ℝ))) (i : Fin r) :
    |((returnRows s rows).map (Int.cast : ℤ → ℝ) *ᵥ higherCoeffs s p) i -
      integerReturns rows p i| ≤ 1/(F:ℝ) := by
  rw [returnRows_apply rows p hp]
  have same : ⌊(F:ℝ) * Int.fract (p.eval ((rows i).2.val:ℝ))⌋ =
      ⌊(F:ℝ) * Int.fract (p.eval ((rows i).1.val:ℝ))⌋ := by
    rw [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)),
        ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    exact_mod_cast hrows i
  convert box_scaled_sub_of_same_floor (by exact_mod_cast hF) same using 1
  unfold integerReturns Int.fract
  push_cast
  ring_nf

/-- Fixing a visited box and the integer part of the value pins down
the anchor to an interval of width 1/F on the real line. -/
theorem anchor_close {F : ℕ} (hF : 0 < F) {u v : ℝ}
    (hbin : boxIndex F u = boxIndex F v) (hz : ⌊u⌋ = ⌊v⌋) : |u-v| ≤ 1/(F:ℝ) := by
  have same : ⌊(F:ℝ) * Int.fract u⌋ = ⌊(F:ℝ) * Int.fract v⌋ := by
    rw [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)),
        ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    exact_mod_cast hbin
  have h := box_scaled_sub_of_same_floor (by exact_mod_cast hF) same
  have he : Int.fract u - Int.fract v = u - v := by
    unfold Int.fract; rw [hz]; ring
  rwa [he] at h

end
end Erdos190Lower
