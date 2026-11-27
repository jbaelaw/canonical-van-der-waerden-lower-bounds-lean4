import Erdos190Lower.Definitions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace Erdos190Lower
open Polynomial
open scoped BigOperators

/-- Over the reals, the top even coefficient of a sum of squares cannot cancel. -/
theorem natDegree_sum_squares_pos {D : ℕ} (u : Fin D → Polynomial ℝ)
    (hu : ∃ i, 0 < (u i).natDegree) : 0 < (∑ i, u i ^ 2).natDegree := by
  classical
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image (fun a ↦ (u a).natDegree)
    ⟨i, Finset.mem_univ _⟩
  have hdeg : 0 < (u j).natDegree := hi.trans_le (hmax i (Finset.mem_univ _))
  have hj : u j ≠ 0 := by rintro h; simp [h] at hdeg
  have hc : 0 < (∑ a, u a ^ 2).coeff (2 * (u j).natDegree) := by
    rw [finsetSum_coeff]
    apply Finset.sum_pos'
    · intro a ha
      rcases (hmax a ha).lt_or_eq with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)]
      · rw [← h, coeff_pow_mul_natDegree]; exact sq_nonneg _
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [coeff_pow_mul_natDegree]
      exact sq_pos_of_ne_zero (mt leadingCoeff_eq_zero.mp hj)
  exact (by omega : 0 < 2 * (u j).natDegree).trans_le (le_natDegree_of_ne_zero hc.ne')

private theorem nonconstant_samples {k N : ℕ} (p : Polynomial ℝ) (x : Fin k → Fin N)
    (hp : 0 < p.natDegree) (hk : p.natDegree < k)
    (hx : ∀ i, p.eval (i.val : ℝ) = (x i).val) : ∃ i j, x i ≠ x j := by
  by_contra! hempty
  let j : Fin k := ⟨0, by omega⟩
  have same : p = C ((x j).val : ℝ) := by
    apply eq_of_natDegree_lt_card_of_eval_eq (f := fun t : Fin k ↦ (t.val : ℝ))
    · intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
    · intro a
      rw [hx, hempty a j, eval_C]
    · simpa using hk
  rw [same, natDegree_C] at hp
  omega

/-- The squared norm of a bounded natural digit vector, as an element of the target interval. -/
def digitNorm {N D q M' : ℕ} (digit : Fin N → Fin D → ℕ)
    (bound : ∀ n i, digit n i < q) (hM : D * q ^ 2 < M') (n : Fin N) : Fin M' :=
  ⟨∑ i, digit n i ^ 2, by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin D) _ ↦
      Nat.pow_le_pow_left (Nat.le_of_lt (bound n i)) 2)
    exact (by simpa using h : ∑ i, digit n i ^ 2 ≤ D * q ^ 2).trans_lt hM⟩

/-- The algebraic part of the lift. On a sample with both bits constant it suffices to
represent each coordinate of an injective digit vector by a polynomial of degree at most s. -/
theorem degreeLift_of_digit_representatives {k s N D q M' r : ℕ}
    (hs : s < k) (digit : Fin N → Fin D → ℕ) (hinj : Function.Injective digit)
    (bound : ∀ n i, digit n i < q) (hM : D * q ^ 2 < M')
    (b₁ b₂ : Fin N → Bool)
    (hrep : ∀ (p : Polynomial ℝ) (x : Fin k → Fin N), 0 < p.natDegree → p.natDegree ≤ s →
      (∀ t, p.eval (t.val : ℝ) = (x t).val) →
      (∀ t t', b₁ (x t) = b₁ (x t')) → (∀ t t', b₂ (x t) = b₂ (x t')) →
      ∀ i, ∃ u : Polynomial ℝ, u.natDegree ≤ s ∧ ∀ t, u.eval (t.val : ℝ) = digit (x t) i)
    (c' : Fin M' → Fin r) (hc' : Avoids k (2*s) M' c') :
    ∃ c : Fin N → Fin (4*r), Avoids k s N c := by
  classical
  let e : (Bool × Bool × Fin r) ≃ Fin (4*r) := Fintype.equivFinOfCardEq (by simp; omega)
  let φ := digitNorm digit bound hM
  refine ⟨fun n ↦ e (b₁ n, b₂ n, c' (φ n)), ?_⟩
  intro p x hp hsdeg hx hmono
  have heq t t' := e.injective (hmono t t')
  have reps := hrep p x hp hsdeg hx (fun t t' ↦ congrArg Prod.fst (heq t t'))
    (fun t t' ↦ congrArg (fun z : Bool × Bool × Fin r ↦ z.2.1) (heq t t'))
  choose u hu huval using reps
  obtain ⟨a, b, hdiff⟩ := nonconstant_samples p x hp (hsdeg.trans_lt hs) hx
  have hpos : ∃ i, 0 < (u i).natDegree := by
    by_contra! hzero
    apply hdiff
    apply hinj
    funext i
    have hz := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hzero i))
    apply Nat.cast_injective (R := ℝ)
    rw [← huval i a, ← huval i b, hz, eval_C, eval_C]
  let P := ∑ i, u i ^ 2
  have hP : P.natDegree ≤ 2 * s := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (hu i)
  apply hc' P (φ ∘ x) (natDegree_sum_squares_pos u hpos) hP
  · intro t
    simp [P, φ, Function.comp_apply, digitNorm, eval_finsetSum, huval]
  · intro t t'
    exact congrArg (fun z : Bool × Bool × Fin r ↦ z.2.2) (heq t t')

end Erdos190Lower
