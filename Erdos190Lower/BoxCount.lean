import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Counting box-word comparisons

An affine comparison is specified by a normal and a real threshold. Two strict
comparisons, one in each direction, encode the full sign including equality.
The number of signatures is polynomial in the number of comparisons, with
exponent the dimension of the parameter space.
-/

open scoped BigOperators

namespace Erdos190Lower

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- Every positive support realized by the affine inequalities. -/
noncomputable def positiveSupports (a : ι → Module.Dual ℝ V) (b : ι → ℝ) :
    Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (fun t => ∃ x : V, ∀ i, i ∈ t ↔ b i < a i x)

private theorem shatter_realizes (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    {s : Finset ι} [DecidableEq ι] (h : (positiveSupports a b).Shatters s)
    (P : s → Prop) : ∃ x : V, ∀ i : s, b i < a i x ↔ P i := by
  classical
  let t := s.filter (fun i => ∃ hi : i ∈ s, P ⟨i,hi⟩)
  obtain ⟨u, hu, he⟩ := h (Finset.filter_subset _ _ : t ⊆ s)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2
  refine ⟨x, fun i => ?_⟩
  have ht : i.val ∈ t ↔ P i := by simp [t,i.property]
  change s ∩ u = t at he
  rw [← ht, ← he, Finset.mem_inter, ← hx]
  simp [i.property]

/-- If every sign assignment on a subfamily is realized, its normals are independent.
Opposite assignments cancel the affine thresholds after subtraction. -/
theorem linearIndependent_of_shattered (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    {s : Finset ι} [DecidableEq ι] (h : (positiveSupports a b).Shatters s) :
    LinearIndependent ℝ (fun i : s => a i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  obtain ⟨x,hx⟩ := shatter_realizes a b h (fun j => 0 < w j)
  obtain ⟨y,hy⟩ := shatter_realizes a b h (fun j => w j < 0)
  let z (j : s) := w j * (a j x - a j y)
  have hpos (j : s) (hj : w j ≠ 0) : 0 < z j := by
    rcases lt_or_gt_of_ne hj with hj | hj
    · have h₁ := (hy j).2 hj
      have h₂ := le_of_not_gt (fun ha => (not_lt_of_ge hj.le) ((hx j).1 ha))
      exact mul_pos_of_neg_of_neg hj (sub_neg.mpr (lt_of_le_of_lt h₂ h₁))
    · have h₁ := (hx j).2 hj
      have h₂ := le_of_not_gt (fun ha => (not_lt_of_ge hj.le) ((hy j).1 ha))
      exact mul_pos hj (sub_pos.mpr (lt_of_le_of_lt h₂ h₁))
  have hn (j : s) : 0 ≤ z j := by
    by_cases e : w j = 0
    · simp [z,e]
    · exact (hpos j e).le
  have hz : ∑ j, z j = 0 := by
    simpa [z, LinearMap.sum_apply, LinearMap.smul_apply, map_sub, mul_sub, Finset.sum_sub_distrib] using
      congrArg (fun f : Module.Dual ℝ V => f (x-y)) hw
  by_contra hi
  exact (not_lt_of_ge (le_of_eq hz)) (Finset.sum_pos' (fun j _ => hn j)
    ⟨i, Finset.mem_univ _, hpos i hi⟩)

theorem positiveSupports_card_le (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    [FiniteDimensional ℝ V] :
    (positiveSupports a b).card ≤
      ∑ j ∈ Finset.Iic (Module.finrank ℝ V), (Fintype.card ι).choose j := by
  classical
  have hv : (positiveSupports a b).vcDim ≤ Module.finrank ℝ V := by
    apply Finset.sup_le
    intro s hs
    simpa [Subspace.dual_finrank_eq] using
      (linearIndependent_of_shattered a b (Finset.mem_shatterer.mp hs)).fintype_card_le_finrank
  exact ((Finset.card_le_card_shatterer _).trans Finset.card_shatterer_le_sum_vcDim).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hv)
      (fun _ _ _ => Nat.zero_le _))

/-- Both orientations of each comparison are present. A zero sign puts neither
orientation into the support. -/
noncomputable def hyperplaneSignatures (a : ι → Module.Dual ℝ V) (b : ι → ℝ) :=
  positiveSupports (fun p : ι × Bool => if p.2 then a p.1 else -(a p.1))
    (fun p : ι × Bool => if p.2 then b p.1 else -(b p.1))

private theorem choose_double_bound (u j : ℕ) : (2*u).choose j ≤ 2 * (u+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have eq := Nat.choose_succ_right_eq (2*u) (j+1)
      have h₁ : (2*u).choose (j+1+1) * 2 ≤ (2*u).choose (j+1) * (2*u) := calc
        _ ≤ (2*u).choose (j+1+1) * (j+1+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := eq
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h₂ := Nat.mul_le_mul_right (2*u) ih
      have h₃ : (2*u).choose (j+1+1) ≤ 2*(u+1)^(j+1)*u := by nlinarith
      rw [pow_succ (u+1) (j+1)]
      exact h₃.trans (by nlinarith)

/-- The sign-pattern estimate used in Lemma 2.2, including all the faces
where one or more affine comparisons are equalities. -/
theorem hyperplaneSignatures_card_le (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    [FiniteDimensional ℝ V] :
    (hyperplaneSignatures a b).card ≤
      (Module.finrank ℝ V + 1)^2 * (Fintype.card ι + 1)^(Module.finrank ℝ V) := by
  let d := Module.finrank ℝ V
  let u := Fintype.card ι
  have h : (hyperplaneSignatures a b).card ≤ ∑ j ∈ Finset.Iic d, (2*u).choose j := by
    unfold hyperplaneSignatures
    simpa only [d, u, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm (Fintype.card ι) 2] using
      (positiveSupports_card_le (fun p : ι × Bool => if p.2 then a p.1 else -(a p.1))
        (fun p : ι × Bool => if p.2 then b p.1 else -(b p.1)))
  by_cases hd : d = 0
  · change _ ≤ (d+1)^2 * (u+1)^d
    rw [hd, ← Nat.range_succ_eq_Iic] at h
    simpa [hd] using h
  have h₁ : ∑ j ∈ Finset.Iic d, (2*u).choose j ≤
      ∑ _j ∈ Finset.Iic d, 2*(u+1)^d := by
    apply Finset.sum_le_sum
    intro j hj
    exact (choose_double_bound _ _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Finset.mem_Iic.mp hj)))
  change _ ≤ (d+1)^2 * (u+1)^d
  calc
    _ ≤ _ := h.trans h₁
    _ = ((d+1)*2)*(u+1)^d := by simp [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left (d+1) (show 2 ≤ d+1 by omega)])

/-- Integer box indices whose entries lie in prescribed finite windows. -/
noncomputable def floorWordFamily (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    (R : ι → Finset ℤ) : Finset ((i : ι) → R i) := by
  classical
  exact Finset.univ.filter (fun w => ∃ x : V, ∀ i, ⌊a i x + b i⌋ = (w i).val)

@[simp] theorem mem_floorWordFamily (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    (R : ι → Finset ℤ) (w : (i : ι) → R i) :
    w ∈ floorWordFamily a b R ↔ ∃ x : V, ∀ i, ⌊a i x + b i⌋ = (w i).val := by
  classical
  simp [floorWordFamily]

/-- Each admissible integer floor word is recovered by comparing the affine
forms to the integers in their respective windows. This version uses only
strict comparisons and therefore needs one orientation per threshold. -/
theorem floorWordFamily_card_le (a : ι → Module.Dual ℝ V) (b : ι → ℝ)
    (R : ι → Finset ℤ) [FiniteDimensional ℝ V] :
    (floorWordFamily a b R).card ≤ (Module.finrank ℝ V+1) *
      ((∑ i,(R i).card)+1)^(Module.finrank ℝ V) := by
  classical
  let T := (i : ι) × R i
  let A : T → Module.Dual ℝ V := fun p => -(a p.1)
  let B : T → ℝ := fun p => b p.1 - (p.2.val : ℝ)
  let encode (w : (i : ι) → R i) : Finset T :=
    Finset.univ.filter fun p => (w p.1).val < p.2.val
  have henc : (floorWordFamily a b R).card ≤ (positiveSupports A B).card := by
    apply Finset.card_le_card_of_injOn encode
    · intro w hw
      obtain ⟨x, hx⟩ := (mem_floorWordFamily _ _ _ _).1 hw
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,x,fun p => ?_⟩
      simp only [encode, Finset.mem_filter, Finset.mem_univ, true_and, ← hx, Int.floor_lt]
      change _ ↔ b p.1 - (p.2.val : ℝ) < -(a p.1 x)
      constructor <;> intro h <;> linarith
    · intro w _ v _ h
      funext i
      apply Subtype.ext
      have each (r : R i) : (w i).val < r.val ↔ (v i).val < r.val := by
        have e := congrArg (fun S : Finset T => (⟨i,r⟩ : T) ∈ S) h
        simpa [encode] using Iff.of_eq e
      exact le_antisymm (le_of_not_gt (fun e => (lt_irrefl _ ((each (w i)).2 e))))
        (le_of_not_gt (fun e => (lt_irrefl _ ((each (v i)).1 e))))
  let d := Module.finrank ℝ V
  let n := Fintype.card T
  have hb : ∀ j ∈ Finset.Iic d, n.choose j ≤ (n+1)^d := by
    intro j hj
    exact (Nat.choose_le_pow n j).trans
      ((Nat.pow_le_pow_left (by omega : n ≤ n+1) j).trans
        (Nat.pow_le_pow_right (by omega) (Finset.mem_Iic.mp hj)))
  have h' : (floorWordFamily a b R).card ≤ (d+1) * (n+1)^d := calc
    _ ≤ _ := henc.trans (positiveSupports_card_le A B)
    _ ≤ ∑ _j ∈ Finset.Iic d, (n+1)^d := Finset.sum_le_sum hb
    _ = _ := by simp
  simpa [n, T, d, Fintype.card_sigma] using h'

/-- The evaluation form of an orbit, scaled by the number of grid intervals.
Integer reduction of its floor modulo the grid size yields the torus box index. -/
noncomputable def gridEvaluation (s : ℕ) (F t : ℝ) :
    Module.Dual ℝ (Fin (s+1) → ℝ) :=
  ∑ j : Fin (s+1), (F*t^j.val) • LinearMap.proj j

@[simp] theorem gridEvaluation_apply (s : ℕ) (F t : ℝ) (α : Fin (s+1) → ℝ) :
    gridEvaluation s F t α = F * ∑ j : Fin (s+1), α j * t^j.val := by
  simp only [gridEvaluation, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The estimate for a polynomial orbit in one coordinate, at arbitrary
sampling times, with integer grid candidates prescribed at each time. -/
theorem polynomialFloorWords_card_le (s : ℕ) (F : ℝ) (t : ι → ℝ) (R : ι → Finset ℤ) :
    (floorWordFamily (fun i => gridEvaluation s F (t i)) (fun _ => 0) R).card ≤
      (s+2) * ((∑ i, (R i).card)+1)^(s+1) := by
  simpa [Module.finrank_fin_fun] using floorWordFamily_card_le (fun i => gridEvaluation s F (t i))
    (fun _ => 0) R

end Erdos190Lower
