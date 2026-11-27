import Erdos190Lower.BoxWords
import Erdos190Lower.Returns
import Erdos190Lower.Digits
import Erdos190Lower.ShortReturn

/-! From a short return in the first grid to a polynomial representative of small oscillation. -/

namespace Erdos190Lower
open Finset Polynomial

/-- Fractional parts belonging to the same grid cell differ by less than its width. -/
theorem fract_close_of_boxIndex_eq {x y : ℝ} {F : ℕ} (hF : 0 < F)
    (hxy : boxIndex F x = boxIndex F y) : |Int.fract x - Int.fract y| < 1 / (F:ℝ) := by
  have hh : (0:ℝ) < F := by exact_mod_cast hF
  have hx := Nat.floor_le (mul_nonneg hh.le (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg hh.le (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((F:ℝ)*Int.fract x)
  have hy' := Nat.lt_floor_add_one ((F:ℝ)*Int.fract y)
  unfold boxIndex at hxy
  rw [hxy] at hx hx'
  rw [abs_lt, ← neg_div]
  constructor
  · apply (div_lt_iff₀ hh).mpr; linarith
  · apply (lt_div_iff₀ hh).mpr; linarith

/-- A cluster of s+1 returns in a window of length H produces a real polynomial
representing the shifted, scaled fractional parts. Its oscillation on the original
sample is bounded independently of the integer values of the polynomial. -/
theorem representative_of_short_grid_return {k s H F u : ℕ} (p : ℝ[X])
    (hp : p.natDegree ≤ s) (S : Finset ℕ) (hc : S.card = s+1)
    (hS : ∀ i ∈ S, i ≤ H) (hinside : ∀ i ∈ S, u + i < k) (hF : 0 < F)
    (hbox : ∀ i ∈ S, boxIndex F (p.eval ((u+i:ℕ):ℝ)) = boxIndex F (p.eval (u:ℝ))) (τ : ℝ) :
    ∃ g : ℝ[X], g.natDegree ≤ s ∧
      (∀ j : Fin k, Int.fract (g.eval (j.val:ℝ)) =
        Int.fract ((H.factorial:ℝ) * p.eval (j.val:ℝ) - τ)) ∧
      ∀ j j' : Fin k, |g.eval (j.val:ℝ) - g.eval (j'.val:ℝ)| ≤
        2 * (((s+1:ℕ):ℝ) * ((H.factorial:ℝ) * (1/(F:ℝ)) * (k:ℝ)^s)) := by
  let A := p.comp (X + C (u:ℝ)) - C (p.eval (u:ℝ))
  let e := fun i : ℕ => Int.fract (p.eval ((u+i:ℕ):ℝ)) - Int.fract (p.eval (u:ℝ))
  let z := fun i : ℕ => ⌊p.eval ((u+i:ℕ):ℝ)⌋ - ⌊p.eval (u:ℝ)⌋
  have hAc : A.natDegree ≤ s := by
    apply (natDegree_sub_le ..).trans (max_le _ (by simp))
    exact natDegree_comp_le.trans (by simpa only [natDegree_X_add_C, mul_one] using hp)
  have hA : A.degree < S.card := lt_of_le_of_lt degree_le_natDegree
    (WithBot.coe_lt_coe.mpr (show A.natDegree < S.card by omega))
  have hdata (i : ℕ) : A.eval (i:ℝ) = (z i:ℝ) + e i := by
    simp only [A,z,e,eval_comp,eval_sub,eval_add,eval_X,eval_C,Int.fract,Int.cast_sub,Nat.cast_add]
    rw [add_comm (i:ℝ) (u:ℝ)]
    ring
  obtain ⟨E, hd, hcong, herr⟩ := small_return_representative hS hA z e
    (fun i _ => hdata i) (fun i hi => (fract_close_of_boxIndex_eq hF (hbox i hi)).le)
  let g := C ((H.factorial:ℝ) * p.eval (u:ℝ) - τ) + E.comp (X-C (u:ℝ))
  have hd' : E.natDegree ≤ s := by
    by_cases hn : E = 0
    · simp [hn]
    · have he := (natDegree_lt_iff_degree_lt hn).mpr hd
      omega
  have hg (j : Fin k) : g.eval (j.val:ℝ) = (H.factorial:ℝ) * p.eval (u:ℝ) - τ +
      E.eval (((j.val:ℤ) - u : ℤ):ℝ) := by simp [g,eval_comp]
  refine ⟨g, (natDegree_add_le ..).trans (max_le (by rw [natDegree_C]; omega) (natDegree_comp_le.trans (?_ : _ ≤ s))), ?_, ?_⟩
  · simpa only [natDegree_X_sub_C, mul_one] using hd'
  · intro j
    obtain ⟨n, hn⟩ := hcong ((j.val:ℤ)-u)
    have hAe : A.eval (((j.val:ℤ)-u : ℤ):ℝ) = p.eval (j.val:ℝ) - p.eval (u:ℝ) := by
      simp [A,eval_comp]
    rw [hAe] at hn
    have eq : (H.factorial:ℝ) * p.eval (j.val:ℝ) - τ = (n:ℝ) + g.eval (j.val:ℝ) := by
      rw [hg]; linarith only [hn]
    rw [eq,Int.fract_intCast_add]
  · have err (j : Fin k) := herr ((j.val:ℤ)-u) k (Nat.cast_nonneg _) (by
        intro i hi
        have hu := hinside i hi
        have hz : - (k:ℤ) ≤ ((j.val:ℤ)-u)-i ∧ ((j.val:ℤ)-u)-i ≤ k := by
          have := j.isLt; omega
        rw [abs_le]
        exact_mod_cast hz)
    intro j j'
    rw [hg,hg]
    simp only [add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (by
      have h1 := err j
      have h2 := err j'
      rw [hc] at h1 h2
      simp only [Nat.add_sub_cancel] at h1 h2
      linarith)

theorem gridWidth_pos {k : ℕ} (hk : 0 < k) (s : ℕ) : 0 < gridWidth k s := by
  unfold gridWidth
  positivity

private theorem grid_error_lt {k : ℕ} (hk : 0 < k) (s : ℕ) :
    2 * (((s+1:ℕ):ℝ) * (((returnCutoff k s).factorial:ℝ) * (1 / (gridWidth k s:ℝ)) * (k:ℝ)^s)) < 1/8 := by
  have h0 : 0 < (gridWidth k s : ℝ) := by exact_mod_cast gridWidth_pos hk s
  have hpow : k^s ≤ (2*k)^(s+1) := (Nat.pow_le_pow_left (by omega : k ≤ 2*k) s).trans
    (Nat.pow_le_pow_right (by omega : 0 < 2*k) (Nat.le_succ s))
  have hF : 64*(s+1)*(returnCutoff k s).factorial*k^s ≤ gridWidth k s := by
    unfold gridWidth
    exact Nat.mul_le_mul_left _ hpow
  have hF' : (64:ℝ)*(s+1)*(returnCutoff k s).factorial*(k:ℝ)^s ≤ gridWidth k s := by exact_mod_cast hF
  have hpos : 0 < ((64:ℝ)*(s+1)*(returnCutoff k s).factorial*(k:ℝ)^s) := by positivity
  push_cast
  field_simp
  nlinarith only [hF',hpos]

/-- Polynomial orbits giving the coordinates n/q, ..., n/q^D of the first grid. -/
noncomputable def coarseOrbit {D : ℕ} (p : ℝ[X]) (q : ℕ) (i : Fin D) : ℝ[X] :=
  C (((q:ℝ) ^ (i.val+1))⁻¹) * p

theorem coarseOrbit_natDegree_le {D : ℕ} (p : ℝ[X]) (q : ℕ) (i : Fin D) :
    (coarseOrbit p q i).natDegree ≤ p.natDegree := natDegree_C_mul_le ..

@[simp] theorem eval_coarseOrbit {D : ℕ} (p : ℝ[X]) (q : ℕ) (i : Fin D) (j : ℝ) :
    (coarseOrbit p q i).eval j = p.eval j / (q:ℝ)^(i.val+1) := by
  simp [coarseOrbit, div_eq_mul_inv, mul_comm]

/-- A return of the first grid on actual integer samples gives a congruent
polynomial of oscillation less than 1/8 for each shifted digit coordinate. -/
theorem first_representative_of_window {k s D q : ℕ} (hk : 0 < k)
    (p : ℝ[X]) (x : Fin k → Fin (q^D)) (hp : p.natDegree ≤ s)
    (hx : ∀ j, p.eval (j.val:ℝ) = (x j).val)
    {a z : Fin k}
    (hw : ReturnWindow (wordOf (D := D) k (gridWidth k s) (gridWidth_pos hk s) (coarseOrbit p q)) s a z)
    (hspan : z.val - a.val ≤ returnCutoff k s) (τ : ℝ) (i : Fin D) :
    ∃ g : ℝ[X], g.natDegree ≤ s ∧
      (∀ j : Fin k, Int.fract (g.eval (j.val:ℝ)) =
        shiftedCoord q (returnCutoff k s).factorial (x j).val (i.val+1) τ) ∧
      ∀ j j' : Fin k, |g.eval (j.val:ℝ) - g.eval (j'.val:ℝ)| < 1/8 := by
  obtain ⟨S,hc,_,_,hs⟩ := hw.shiftedNodes hspan
  have ht (b) (hb : b ∈ S) : a.val + b < k := by
    obtain ⟨j,hj,_⟩ := (hs b hb).2
    exact hj ▸ j.isLt
  have hbox (b) (hb : b ∈ S) :
      boxIndex (gridWidth k s) ((coarseOrbit p q i).eval ((a.val+b:ℕ):ℝ)) =
      boxIndex (gridWidth k s) ((coarseOrbit p q i).eval (a.val:ℝ)) := by
    obtain ⟨j,hj,heq⟩ := (hs b hb).2
    rw [← hj]
    exact congrArg Fin.val (congrFun heq i)
  obtain ⟨g,hd,hg,ho⟩ := representative_of_short_grid_return (coarseOrbit p q i)
    ((coarseOrbit_natDegree_le ..).trans hp) S hc (fun b hb => (hs b hb).1) ht (gridWidth_pos hk s) hbox τ
  refine ⟨g,hd,?_,fun j j' => (ho j j').trans_lt (grid_error_lt hk s)⟩
  intro j
  rw [hg,eval_coarseOrbit,hx,shiftedCoord,mul_div_assoc]

end Erdos190Lower
