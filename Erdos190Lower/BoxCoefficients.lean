import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Finset
open scoped BigOperators Matrix

namespace Erdos190Lower

/-- Leibniz's formula bounds the determinant by the number of permutations times
an upper bound on the absolute value of each product. -/
theorem box_abs_det_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) {H : ℝ}
    (hA : ∀ i j, |A i j| ≤ H) : |A.det| ≤ r.factorial * H ^ r := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), H ^ r := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      simpa using (Finset.prod_le_prod (s := (univ : Finset (Fin r)))
        (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => hA (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

/-- The absolute size of a matrix-vector product from entrywise bounds. -/
theorem box_abs_mulVec_le {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℝ) (x : Fin n → ℝ)
    {H e : ℝ} (hH : 0 ≤ H) (hA : ∀ i j, |A i j| ≤ H) (hx : ∀ j, |x j| ≤ e) (i : ι) :
    |(A *ᵥ x) i| ≤ n * (H * e) := by
  change |∑ j : Fin n, A i j * x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs (fun j => A i j * x j) _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, H * e := by
      apply sum_le_sum
      intro j _
      exact (abs_mul ..).le.trans (mul_le_mul (hA i j) (hx j) (abs_nonneg _) hH)
    _ = _ := by simp

/-- Rounding a nonsingular integer system controls all its pivot variables.
The scale `e` bounds each component of the residual `A *ᵥ x`. -/
theorem box_pivot_stability {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0)
    {H e : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (x : Fin r → ℝ)
    (hx : ∀ i, |(A.map (Int.cast : ℤ → ℝ) *ᵥ x) i| ≤ e) (i : Fin r) :
    |x i| ≤ r * ((r.factorial * H ^ r) * e) := by
  let M := A.map (Int.cast : ℤ → ℝ)
  have hM : ∀ u v, |M u v| ≤ H := hA
  have hdet : (1 : ℝ) ≤ |M.det| := by
    have hdi : 1 ≤ |A.det| := by have := abs_pos.mpr hd; omega
    have he : (A.det : ℝ) = M.det := Int.cast_det A
    rw [← he, ← Int.cast_abs]; exact_mod_cast hdi
  have hAdj (u v) : |M.adjugate u v| ≤ r.factorial * H ^ r := by
    rw [Matrix.adjugate_apply]
    apply box_abs_det_le
    intro i j
    by_cases hi : i = v
    · subst i
      rw [Matrix.updateRow_self]
      by_cases hj : j = u
      · simpa [hj] using hH
      · simpa [Pi.single_eq_of_ne hj] using (zero_le_one.trans hH)
    · simpa only [Matrix.updateRow_ne hi] using hM i j
  have he : (M.adjugate *ᵥ (M *ᵥ x)) i = M.det * x i := by
    simp [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec]
  have bound := box_abs_mulVec_le M.adjugate (M *ᵥ x) (H := r.factorial * H ^ r) (e := e)
    (by positivity) hAdj hx i
  rw [he, abs_mul] at bound
  exact (le_mul_of_one_le_left (abs_nonneg _) hdet).trans bound

/-- Coefficients in the same bin have separation bounded by the mesh size. -/
theorem box_scaled_sub_of_same_floor {F x y : ℝ} (hF : 0 < F)
    (h : ⌊F * x⌋ = ⌊F * y⌋) : |x-y| ≤ 1/F := by
  apply (le_div_iff₀ hF).mpr
  rw [← abs_of_pos hF, ← abs_mul, abs_le]
  have hx := Int.floor_le (F*x)
  have hy := Int.floor_le (F*y)
  have hx' := Int.lt_floor_add_one (F*x)
  have hy' := Int.lt_floor_add_one (F*y)
  rw [h] at hx hx'
  constructor <;> linarith

/-- Two points with the same rounded returns and free coefficient bins have
controlled separation in each pivot coefficient, uniformly in the grid width. -/
theorem rounded_pivot_bound {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0)
    (B : Matrix (Fin r) (Fin m) ℝ) {H e : ℝ} (hH : 1 ≤ H)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (hB : ∀ i j, |B i j| ≤ H)
    (x x' : Fin r → ℝ) (y y' : Fin m → ℝ) (z : Fin r → ℤ)
    (hy : ∀ j, |y j - y' j| ≤ e)
    (hx : ∀ i, |(A.map (Int.cast : ℤ → ℝ) *ᵥ x) i + (B *ᵥ y) i - z i| ≤ e)
    (hx' : ∀ i, |(A.map (Int.cast : ℤ → ℝ) *ᵥ x') i + (B *ᵥ y') i - z i| ≤ e)
    (i : Fin r) : |x i - x' i| ≤ r * ((r.factorial * H ^ r) * ((2 + m*H) * e)) := by
  let M := A.map (Int.cast : ℤ → ℝ)
  apply box_pivot_stability A hd hH hA (x - x') _ i
  intro u
  have hb := box_abs_mulVec_le B (y - y') (zero_le_one.trans hH) hB hy u
  rw [Matrix.mulVec_sub, Pi.sub_apply] at hb ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hx u)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hx' u)
  obtain ⟨h₅,h₆⟩ := abs_le.mp hb
  rw [abs_le]; constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

/-- Polynomial evaluations with pivot and free terms separated at a fixed time.
The row entries may, in particular, be the appropriate monomials in that time. -/
theorem box_sample_spread {r m : ℕ} (X : Matrix Unit (Fin r) ℝ) (Y : Matrix Unit (Fin m) ℝ)
    {T e u c c' : ℝ} (hT : 0 ≤ T) (hX : ∀ i j, |X i j| ≤ T) (hY : ∀ i j, |Y i j| ≤ T)
    (x x' : Fin r → ℝ) (y y' : Fin m → ℝ) (hc : |c-c'| ≤ e)
    (hx : ∀ i, |x i - x' i| ≤ u) (hy : ∀ i, |y i - y' i| ≤ e) :
    |(c + (X *ᵥ x) () + (Y *ᵥ y) ()) - (c' + (X *ᵥ x') () + (Y *ᵥ y') ())| ≤
      e + r * (T*u) + m * (T*e) := by
  have h1 := box_abs_mulVec_le X (x-x') hT hX hx ()
  have h2 := box_abs_mulVec_le Y (y-y') hT hY hy ()
  rw [Matrix.mulVec_sub, Pi.sub_apply] at h1 h2
  rw [abs_le] at hc h1 h2 ⊢
  constructor <;> linarith

/-- Finite candidate window for the integer floors of a family with bounded
oscillation after scaling by the grid size. -/
def floorWindow (anchor : ℤ) (R : ℕ) : Finset ℤ := Icc (anchor-R) (anchor+R)

@[simp] theorem floorWindow_card (anchor : ℤ) (R : ℕ) :
    (floorWindow anchor R).card = 2 * R + 1 := by
  simp only [floorWindow, Int.card_Icc]; omega

theorem floor_mem_window {x y : ℝ} {R : ℕ} (h : |x-y| ≤ R) :
    ⌊x⌋ ∈ floorWindow ⌊y⌋ R := by
  rw [floorWindow, Finset.mem_Icc]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le y]
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one y]

/-- One code for the vector of rounded integer returns and the free-coefficient bins. -/
abbrev BoxParameterCode (r m Z F : ℕ) :=
  (Fin r → Fin (2*Z+1)) × (Fin m → Fin F)

@[simp] theorem boxParameterCode_card (r m Z F : ℕ) :
    Fintype.card (BoxParameterCode r m Z F) = (2*Z+1)^r * F^m := by
  simp [BoxParameterCode]

noncomputable def boxParameterCode {r m Z F : ℕ} (hF : 0 < F)
    (z : Fin r → ℤ) (hz : ∀ i, |z i| ≤ Z) (y : Fin m → ℝ)
    (hy : ∀ j, 0 ≤ y j ∧ y j < 1) : BoxParameterCode r m Z F := by
  refine (⟨fun i => ⟨(z i + Z).toNat, ?_⟩, fun j => ⟨⌊(F:ℝ)*y j⌋.toNat, ?_⟩⟩)
  · obtain ⟨hl,hh⟩ := abs_le.mp (hz i); omega
  · have h := (Int.floor_lt (a := (F:ℝ)*y j) (z := (F:ℤ))).mpr (by
      push_cast
      simpa using mul_lt_mul_of_pos_left (hy j).2 (show (0:ℝ)<F by exact_mod_cast hF))
    omega

/-- Matching codes recover the integer returns exactly and localize each free coordinate. -/
theorem boxParameterCode_eq_imp {r m Z F : ℕ} (hF : 0 < F)
    (z z' : Fin r → ℤ) (hz : ∀ i, |z i| ≤ Z) (hz' : ∀ i, |z' i| ≤ Z)
    (y y' : Fin m → ℝ) (hy : ∀ j, 0 ≤ y j ∧ y j < 1) (hy' : ∀ j, 0 ≤ y' j ∧ y' j < 1)
    (hc : boxParameterCode hF z hz y hy = boxParameterCode hF z' hz' y' hy') :
    z = z' ∧ ∀ j, |y j - y' j| ≤ 1/(F:ℝ) := by
  constructor
  · funext i
    have h : (z i + Z).toNat = (z' i + Z).toNat :=
      congrArg (fun c : BoxParameterCode r m Z F => (c.1 i).val) hc
    obtain ⟨hl,_⟩ := abs_le.mp (hz i)
    obtain ⟨hl',_⟩ := abs_le.mp (hz' i)
    omega
  · intro j
    apply box_scaled_sub_of_same_floor (by exact_mod_cast hF)
    have h : ⌊(F:ℝ)*y j⌋.toNat = ⌊(F:ℝ)*y' j⌋.toNat :=
      congrArg (fun c : BoxParameterCode r m Z F => (c.2 j).val) hc
    have hn := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg F) (hy j).1)
    have hn' := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg F) (hy' j).1)
    omega

end Erdos190Lower
