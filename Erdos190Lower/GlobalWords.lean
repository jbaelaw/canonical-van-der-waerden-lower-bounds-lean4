import Erdos190Lower.Collision
import Erdos190Lower.BoxWords
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Erdos190Lower
open Polynomial
open scoped BigOperators Polynomial Matrix

/-- Ordered pairs of times at which the same box is visited. -/
abbrev CollisionPair {K : ℕ} {B : Type*} (w : Fin K → B) :=
  {ij : Fin K × Fin K // w ij.1 = w ij.2}

/-- All collision constraints on the nonconstant coefficients, in monomial coordinates. -/
def collisionMatrix {K : ℕ} {B : Type*} (s : ℕ) (x : Fin K → ℝ) (w : Fin K → B) :
    Matrix (CollisionPair w) (Fin s) ℝ := fun ij t =>
  x ij.val.2 ^ (t.val + 1) - x ij.val.1 ^ (t.val + 1)

private noncomputable def fromCoeffs {s : ℕ} (v : Fin s → ℝ) : ℝ[X] := X * ofFn s v

private lemma fromCoeffs_eval {s : ℕ} (v : Fin s → ℝ) (y : ℝ) :
    (fromCoeffs v).eval y = ∑ t : Fin s, y ^ (t.val + 1) * v t := by
  simp only [fromCoeffs, eval_mul, eval_X, ofFn_eq_sum_monomial, eval_finsetSum,
    eval_monomial, Finset.mul_sum, pow_succ]
  apply Finset.sum_congr rfl
  intro t _
  ring

private lemma fromCoeffs_degree {s : ℕ} (v : Fin s → ℝ) :
    (fromCoeffs v).natDegree ≤ s := by
  cases s with
  | zero => simp [fromCoeffs]
  | succ n =>
    have hd := ofFn_natDegree_lt (Nat.succ_pos n) v
    exact (natDegree_mul_le (p := (X : ℝ[X])) (q := ofFn (n+1) v)).trans (by rw [natDegree_X, Nat.add_comm]; exact hd)

private lemma fromCoeffs_coeff {s : ℕ} (v : Fin s → ℝ) (j : Fin s) :
    (fromCoeffs v).coeff (j.val + 1) = v j := by
  simp [fromCoeffs, coeff_X_mul, j.isLt]

private lemma fromCoeffs_reconstruct {s : ℕ} (p : ℝ[X]) (hd : p.natDegree ≤ s)
    (h0 : p.coeff 0 = 0) :
    fromCoeffs (fun j : Fin s => p.coeff (j.val + 1)) = p := by
  ext n
  cases n with
  | zero => simp [fromCoeffs, h0]
  | succ n =>
    by_cases h : n < s
    · exact fromCoeffs_coeff _ ⟨n,h⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by omega))]
      simp [fromCoeffs, coeff_X_mul, show s ≤ n by omega]

private lemma collision_ker_iff {K s : ℕ} {B : Type*} (x : Fin K → ℝ) (w : Fin K → B)
    (v : Fin s → ℝ) :
    v ∈ (collisionMatrix s x w).mulVecLin.ker ↔ RespectsParts x w (fromCoeffs v) := by
  change (collisionMatrix s x w).mulVec v = 0 ↔ _
  constructor
  · intro h i j hij
    have hh := congrFun h (⟨(i,j),hij⟩ : CollisionPair w)
    symm
    simpa [Matrix.mulVec, dotProduct, collisionMatrix, sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero, fromCoeffs_eval] using hh
  · intro h
    funext ij
    have he := h ij.val.1 ij.val.2 ij.property
    simpa [Matrix.mulVec, dotProduct, collisionMatrix, sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero, fromCoeffs_eval] using he.symm

/-- The coefficient vectors annihilated by the collision rows are exactly the
normalized polynomials that agree on each part. -/
noncomputable def collisionKerEquiv {K s : ℕ} {B : Type*} (x : Fin K → ℝ) (w : Fin K → B) :
    (collisionMatrix s x w).mulVecLin.ker ≃ₗ[ℝ] collisionSpace s x w where
  toFun v := ⟨fromCoeffs v.val, fromCoeffs_degree _, by simp [fromCoeffs],
    (collision_ker_iff x w _).mp v.property⟩
  invFun f := ⟨fun j => f.val.coeff (j.val+1), (collision_ker_iff x w _).mpr
    (by rw [fromCoeffs_reconstruct _ f.property.1 f.property.2.1]; exact f.property.2.2)⟩
  left_inv v := Subtype.ext (funext fun j => fromCoeffs_coeff _ j)
  right_inv f := Subtype.ext (fromCoeffs_reconstruct _ f.property.1 f.property.2.1)
  map_add' v u := Subtype.ext (by simp [fromCoeffs, mul_add])
  map_smul' c v := Subtype.ext (by simp [fromCoeffs])

theorem collisionMatrix_rank_add {K s : ℕ} {B : Type*} (x : Fin K → ℝ) (w : Fin K → B) :
    (collisionMatrix s x w).rank + Module.finrank ℝ (collisionSpace s x w) = s := by
  rw [← (collisionKerEquiv x w).finrank_eq, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]

/-- Extract a basis from a finite family, indexed by precisely its rank. -/
private theorem select_independent {ι V : Type} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] (v : ι → V) (r : ℕ)
    (hr : r = Module.finrank ℝ (Submodule.span ℝ (Set.range v))) :
    ∃ e : Fin r ↪ ι, LinearIndependent ℝ (v ∘ e) := by
  classical
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ v
  let := Fintype.ofInjective a ha
  have hc : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hind, hspan, hr]
  let E := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨E.toEmbedding.trans ⟨a,ha⟩, hind.comp E E.injective⟩

/-- Independent collision rows and columns can be chosen jointly. The
resulting square real minor has nonzero determinant. -/
theorem rank_minor {ι ν : Type} [Fintype ι] [Fintype ν] (M : Matrix ι ν ℝ) :
    ∃ (rows : Fin M.rank ↪ ι) (cols : Fin M.rank ↪ ν),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨rows, hr⟩ := select_independent M.row M.rank M.rank_eq_finrank_span_row
  let A := M.submatrix rows id
  have hA : A.rank = M.rank := by
    simpa using (LinearIndependent.rank_matrix (M := A) hr)
  obtain ⟨cols, hc⟩ := select_independent A.col M.rank
    (hA.symm.trans A.rank_eq_finrank_span_cols)
  have hu : IsUnit (M.submatrix rows cols) :=
    Matrix.linearIndependent_cols_iff_isUnit.mp hc
  exact ⟨rows, cols, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

end Erdos190Lower
