import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

open Polynomial
open scoped BigOperators Polynomial

namespace Erdos190Lower

/-- Maximum degree of a sum of `a` consecutive polynomial blocks. -/
theorem collision_blocks_degree_le {a d : ℕ} (p : ℝ[X]) (hd : p.natDegree ≤ d)
    (c : ℝ) (f : Fin a → ℝ[X]) (hf : ∀ i, (f i).natDegree ≤ d) :
    (C c + ∑ i : Fin a, p ^ (i : ℕ) * f i).natDegree ≤ a * d := by
  apply natDegree_add_le_of_degree_le (by simp)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le ?_)
  intro i _
  calc
    (p ^ (i : ℕ) * f i).natDegree ≤ (i : ℕ) * d + d :=
      natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hd) (hf i)
    _ = (i.val + 1) * d := (Nat.succ_mul _ _).symm
    _ ≤ a * d := Nat.mul_le_mul_right _ i.isLt

/-- Blocks with zero constant coefficients are independent when multiplied by
successive powers of a fixed polynomial of maximal degree. -/
theorem collision_blocks_eq_zero {a d : ℕ} (p : ℝ[X]) (hp : p ≠ 0)
    (hd : p.natDegree = d) (c : ℝ) (f : Fin a → ℝ[X])
    (hf : ∀ i, (f i).natDegree ≤ d) (h0 : ∀ i, (f i).coeff 0 = 0)
    (h : C c + ∑ i : Fin a, p ^ (i : ℕ) * f i = 0) : c = 0 ∧ ∀ i, f i = 0 := by
  induction a with
  | zero => exact ⟨by simpa using h, fun i => Fin.elim0 i⟩
  | succ a ih =>
    let g : Fin a → ℝ[X] := fun i => f i.castSucc
    let lower : ℝ[X] := C c + ∑ i : Fin a, p ^ (i : ℕ) * g i
    have hsplit : lower + p ^ a * f (Fin.last a) = 0 := by
      simpa only [Fin.sum_univ_castSucc (fun i : Fin (a+1) => p ^ (i : ℕ) * f i),
        Fin.val_castSucc, Fin.val_last, lower, g, add_assoc] using h
    have hlow : lower.natDegree ≤ a * d :=
      collision_blocks_degree_le p hd.le c g (fun i => hf i.castSucc)
    have hlast : f (Fin.last a) = 0 := by
      by_contra hn
      have hpos : 0 < (f (Fin.last a)).natDegree := by
        by_contra! hz
        exact hn (by simpa [h0] using eq_C_of_natDegree_le_zero hz)
      have heq := congrArg natDegree (eq_neg_of_add_eq_zero_left hsplit)
      rw [natDegree_neg, natDegree_mul (pow_ne_zero _ hp) hn, natDegree_pow, hd] at heq
      omega
    have hg : lower = 0 := by simpa [hlast] using hsplit
    obtain ⟨hc, hg0⟩ := ih g (fun i => hf i.castSucc) (fun i => h0 i.castSucc) hg
    exact ⟨hc, Fin.lastCases hlast hg0⟩

end Erdos190Lower
