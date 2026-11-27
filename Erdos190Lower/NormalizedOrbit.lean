import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! # Reduction of polynomial coefficients on the torus -/

namespace Erdos190Lower
open Finset Polynomial
open scoped BigOperators

/-- Truncate at degree s and choose the representative in [0,1) of every coefficient. -/
noncomputable def reducedPoly (s : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ range (s+1), monomial j (Int.fract (p.coeff j))

theorem reducedPoly_natDegree_le (s : ℕ) (p : Polynomial ℝ) : (reducedPoly s p).natDegree ≤ s := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))

theorem reducedPoly_eval (s : ℕ) (p : Polynomial ℝ) (t : ℝ) :
    (reducedPoly s p).eval t = ∑ j ∈ range (s+1), Int.fract (p.coeff j) * t ^ j := by
  simp [reducedPoly, eval_finsetSum, eval_monomial]

/-- At integer times the sample changes only by an integer. -/
theorem eval_reducedPoly_add_int (s : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ s) (n : ℤ) :
    p.eval (n:ℝ) = (reducedPoly s p).eval (n:ℝ) +
      ((∑ j ∈ range (s+1), ⌊p.coeff j⌋ * n^j : ℤ) : ℝ) := by
  rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp), reducedPoly_eval]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_mul, Int.fract_add_floor]

theorem fract_eval_reducedPoly (s : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ s) (n : ℤ) :
    Int.fract ((reducedPoly s p).eval (n:ℝ)) = Int.fract (p.eval (n:ℝ)) := by
  rw [eval_reducedPoly_add_int s p hp n, Int.fract_add_intCast]

/-- The normalized polynomial has the expected sample-size bound including t=h. -/
theorem eval_reducedPoly_bounds_interval (s : ℕ) (p : Polynomial ℝ) {h t : ℝ}
    (hh : 1 ≤ h) (ht : 0 ≤ t) (hth : t ≤ h) :
    0 ≤ (reducedPoly s p).eval t ∧ (reducedPoly s p).eval t ≤ (s+1) * h^s := by
  rw [reducedPoly_eval]
  constructor
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (Int.fract_nonneg _) (pow_nonneg ht j))
  calc
    _ ≤ ∑ _j ∈ range (s+1), h^s := by
      apply Finset.sum_le_sum
      intro j hj
      have he : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
      have pp : t^j ≤ h^s := (pow_le_pow_left₀ ht hth _).trans (pow_le_pow_right₀ hh he)
      exact (mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (pow_nonneg ht _)).trans
        (by simpa using pp)
    _ = _ := by simp

theorem eval_reducedPoly_bounds (s h : ℕ) (p : Polynomial ℝ) (j : Fin h) :
    0 ≤ (reducedPoly s p).eval (j.val:ℝ) ∧
      (reducedPoly s p).eval (j.val:ℝ) ≤ (s+1) * (h:ℝ)^s := by
  have hh : 1 ≤ h := by have := j.isLt; omega
  exact eval_reducedPoly_bounds_interval s p (by exact_mod_cast hh)
    (Nat.cast_nonneg _) (by exact_mod_cast j.isLt.le)

theorem reducedPoly_coeff (s : ℕ) (p : Polynomial ℝ) (j : ℕ) :
    (reducedPoly s p).coeff j = if j ≤ s then Int.fract (p.coeff j) else 0 := by
  classical
  simp [reducedPoly, finsetSum_coeff, coeff_monomial]

theorem reducedPoly_coeff_bounds (s : ℕ) (p : Polynomial ℝ) (j : ℕ) :
    0 ≤ (reducedPoly s p).coeff j ∧ (reducedPoly s p).coeff j < 1 := by
  rw [reducedPoly_coeff]
  split
  · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · norm_num

/-- Removing the initial value sets the constant coefficient to zero before reduction. -/
theorem reducedPoly_sub_initial_eval_zero (s : ℕ) (p : Polynomial ℝ) :
    (reducedPoly s (p - C (p.eval 0))).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, reducedPoly_coeff]
  simp [coeff_zero_eq_eval_zero]

end Erdos190Lower
