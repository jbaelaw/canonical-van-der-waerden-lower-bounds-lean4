import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

namespace Erdos190Lower

open Polynomial Finset

private theorem node_integral_separation {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    1 ≤ |(a.val : ℝ) - b.val| := by
  have hn : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have h' : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

/-- At integer nodes in the sample range, the absolute value of a Lagrange basis
polynomial of degree s is bounded by k^s throughout the sampled times. -/
theorem lagrange_basis_abs_le {k s : ℕ} (u : Fin (s+1) ↪ Fin k)
    (a : Fin (s+1)) (j : Fin k) :
    |(Lagrange.basis univ (fun b => ((u b).val : ℝ)) a).eval (j.val : ℝ)| ≤ (k : ℝ)^s := by
  classical
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ _b ∈ (univ.erase a), (k : ℝ) := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
      intro b hb
      have hne := ne_of_mem_erase hb
      have hsep := node_integral_separation (u.injective.ne hne.symm)
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, abs_mul, abs_inv]
      have hnum : |(j.val : ℝ) - (u b).val| ≤ k := by
        have hj : (j.val : ℝ) < k := by exact_mod_cast j.isLt
        have hu : ((u b).val : ℝ) < k := by exact_mod_cast (u b).isLt
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.val],
          by linarith [Nat.cast_nonneg (α := ℝ) (u b).val]⟩
      calc
        _ ≤ 1 * |(j.val : ℝ) - (u b).val| :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hsep) (abs_nonneg _)
        _ ≤ _ := by simpa using hnum
    _ = _ := by simp

/-- A polynomial of degree at most s that is bounded by w at s+1 distinct
integer times is bounded on the whole sample by (s+1) k^s w. -/
theorem interpolation_sample_abs_le {k s : ℕ} (u : Fin (s+1) ↪ Fin k)
    (p : ℝ[X]) (hd : p.natDegree ≤ s) {w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ a, |p.eval ((u a).val : ℝ)| ≤ w) (j : Fin k) :
    |p.eval (j.val : ℝ)| ≤ (s+1 : ℕ) * (k : ℝ)^s * w := by
  classical
  let v := fun a : Fin (s+1) => ((u a).val : ℝ)
  have hinj : Function.Injective v := by
    intro a b h; apply u.injective; apply Fin.ext
    change ((u a).val : ℝ) = ((u b).val : ℝ) at h
    exact_mod_cast h
  have hd' : p.degree < ↑(univ : Finset (Fin (s+1))).card := by
    simp only [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (show p.natDegree < s+1 by omega))
  have heq := congrArg (fun f : ℝ[X] => f.eval (j.val : ℝ))
    (Lagrange.eq_interpolate (f := p) (s := univ) hinj.injOn hd')
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at heq
  rw [heq]
  calc
    _ ≤ ∑ a : Fin (s+1), |p.eval (v a) * (Lagrange.basis univ v a).eval (j.val : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (s+1), w * (k : ℝ)^s := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul]
      exact mul_le_mul (hs a) (lagrange_basis_abs_le u a j) (abs_nonneg _) hw
    _ = _ := by simp; ring

/-- The fine-partition recovery step.  The sampled fractional parts agree with
a polynomial of degree at most s whenever one cluster is narrow compared with
its distance from the endpoints. The input representative may cross an integer. -/
theorem recover_from_cluster {k s : ℕ} (u : Fin (s+1) ↪ Fin k)
    (g : ℝ[X]) (hd : g.natDegree ≤ s) (y : Fin k → ℝ)
    (hfract : ∀ j, Int.fract (g.eval (j.val : ℝ)) = y j)
    (hosc : ∀ j : Fin k, |g.eval (j.val : ℝ) - g.eval ((u 0).val : ℝ)| < 1/4)
    {w : ℝ} (hw : 0 ≤ w) (hwidth : w ≤ 1/4)
    (hcluster : ∀ a, |y (u a) - y (u 0)| ≤ w)
    (hmargin : ((s+1 : ℕ) : ℝ) * (k : ℝ)^s * w < min (y (u 0)) (1-y (u 0))) :
    ∃ q : ℝ[X], q.natDegree ≤ s ∧ ∀ j : Fin k, q.eval (j.val : ℝ) = y j := by
  let z : ℤ := ⌊g.eval ((u 0).val : ℝ)⌋
  let q := g - C (z : ℝ)
  have hqdeg : q.natDegree ≤ s := by
    exact (natDegree_sub_le _ _).trans (max_le hd (by simp))
  have hq (j : Fin k) : q.eval (j.val : ℝ) = g.eval (j.val : ℝ) - z := by simp [q]
  have hf (j : Fin k) : Int.fract (q.eval (j.val : ℝ)) = y j := by
    rw [hq, Int.fract_sub_intCast, hfract]
  have hzero : q.eval ((u 0).val : ℝ) = y (u 0) := by
    rw [hq, ← hfract]; rfl
  have nodes (a : Fin (s+1)) : q.eval ((u a).val : ℝ) = y (u a) := by
    have H := Int.self_sub_fract (q.eval ((u a).val : ℝ))
    rw [hf] at H
    obtain ⟨ho1,ho2⟩ := abs_lt.mp (hosc (u a))
    obtain ⟨hy1,hy2⟩ := abs_le.mp (hcluster a)
    have h0 := hzero
    rw [hq] at h0
    have he := hq (u a)
    have low : (-1 : ℝ) < (⌊q.eval ((u a).val : ℝ)⌋ : ℤ) := by linarith
    have high : (⌊q.eval ((u a).val : ℝ)⌋ : ℤ) < (1 : ℝ) := by linarith
    have ep : ⌊q.eval ((u a).val : ℝ)⌋ = 0 := by
      norm_cast at low high
      omega
    rw [ep, Int.cast_zero] at H
    linarith
  refine ⟨q,hqdeg, fun j => ?_⟩
  let r := q - C (y (u 0))
  have hr : r.natDegree ≤ s := (natDegree_sub_le _ _).trans (max_le hqdeg (by simp))
  have hn (a : Fin (s+1)) : |r.eval ((u a).val : ℝ)| ≤ w := by
    simpa [r,nodes] using hcluster a
  have h := (interpolation_sample_abs_le u r hr hw hn j).trans_lt hmargin
  simp only [r, eval_sub, eval_C, lt_min_iff] at h
  obtain ⟨lo,_⟩ := abs_lt.mp h.1
  obtain ⟨_,hi⟩ := abs_lt.mp h.2
  rw [← hf]
  exact (Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩).symm

/-- Distance to the nearer end of the unit interval. -/
def endpointDistance (x : ℝ) : ℝ := min x (1-x)

private theorem dyadic_band_exists {p : ℕ} {d : ℝ} (h1 : d ≤ 1) (hp : 1 ≤ d*2^p) :
    ∃ e : Fin (p+1), 1 ≤ d * 2^e.val ∧ d * 2^e.val ≤ 2 := by
  induction p with
  | zero => exact ⟨0, by simpa using hp, by simpa using h1.trans (by norm_num : (1:ℝ) ≤ 2)⟩
  | succ p ih =>
    by_cases h : 1 ≤ d*2^p
    · obtain ⟨e,he⟩ := ih h
      exact ⟨e.castSucc, he⟩
    · refine ⟨Fin.last _,hp,?_⟩
      change d * 2^(p+1) ≤ 2
      rw [pow_succ, ← mul_assoc]
      linarith

/-- A finite labeling of the points at endpoint distance at least 2⁻ᵖ.
The labels record a side, a dyadic scale, and an equal-width subdivision.
Points with a shared label have small separation relative to their endpoint distance. -/
theorem exists_fine_partition (p B : ℕ) :
    let S := {x : ℝ // 1 ≤ endpointDistance x * 2^p}
    ∃ label : S → Bool × Fin (p+1) × Fin (2*B+1),
      ∀ x z, label x = label z →
      |x.val-z.val| * B < endpointDistance x.val := by
  classical
  dsimp only
  let S := {x : ℝ // 1 ≤ endpointDistance x * 2^p}
  have half (x : ℝ) : endpointDistance x ≤ 1/2 := by
    unfold endpointDistance
    by_cases h : x ≤ 1/2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have band (x : S) := dyadic_band_exists (d:=endpointDistance x.val)
    (p:=p) ((half _).trans (by norm_num)) x.property
  let e (x : S) := (band x).choose
  have he (x : S) : 1 ≤ endpointDistance x.val * 2^(e x).val ∧
      endpointDistance x.val * 2^(e x).val ≤ 2 := (band x).choose_spec
  let t (x : S) := endpointDistance x.val * 2^(e x).val * B
  have ht (x : S) : 0 ≤ t x ∧ t x ≤ (2*B:ℕ) := by
    change 0 ≤ endpointDistance x.val * 2^(e x).val * B ∧ _ ≤ _
    push_cast
    exact ⟨mul_nonneg (by linarith [(he x).1]) (Nat.cast_nonneg _),
       mul_le_mul_of_nonneg_right (he x).2 (Nat.cast_nonneg _)⟩
  let b (x : S) : Fin (2*B+1) := ⟨⌊t x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (ht x).2)⟩
  refine ⟨fun x => (decide (x.val ≤ 1/2), e x, b x), ?_⟩
  intro x z hx
  have hside := congrArg Prod.fst hx
  have heq := congrArg (fun a : Bool × Fin (p+1) × Fin (2*B+1) => a.2.1) hx
  have hbin := congrArg (fun a : Bool × Fin (p+1) × Fin (2*B+1) => a.2.2.val) hx
  change e x = e z at heq
  change ⌊t x⌋₊ = ⌊t z⌋₊ at hbin
  change decide (x.val ≤ 1/2) = decide (z.val ≤ 1/2) at hside
  have hab : |t x-t z| < 1 := by
    have h₁ := Nat.floor_le (ht x).1
    have h₂ := Nat.floor_le (ht z).1
    have h₃ := Nat.lt_floor_add_one (t x)
    have h₄ := Nat.lt_floor_add_one (t z)
    rw [hbin] at h₁ h₃
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have sides : (x.val ≤ 1/2) ↔ (z.val ≤ 1/2) := by simpa only [decide_eq_decide] using hside
  have hdiff : |x.val - z.val| = |endpointDistance x.val - endpointDistance z.val| := by
    by_cases h : x.val ≤ 1/2
    · have hz : z.val ≤ 1/2 := sides.mp h
      simp only [endpointDistance, min_eq_left (show x.val ≤ 1-x.val by linarith),
        min_eq_left (show z.val ≤ 1-z.val by linarith)]
    · have hz : ¬ z.val ≤ 1/2 := fun hz => h (sides.mpr hz)
      simp only [endpointDistance, min_eq_right (show 1-x.val ≤ x.val by linarith),
        min_eq_right (show 1-z.val ≤ z.val by linarith)]
      rw [show 1-x.val-(1-z.val) = -(x.val-z.val) by ring, abs_neg]
  change |endpointDistance x.val * 2^(e x).val * B -
      endpointDistance z.val * 2^(e z).val * B| < 1 at hab
  rw [← heq, ← sub_mul, ← sub_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(e x).val), abs_of_nonneg (Nat.cast_nonneg B : (0:ℝ) ≤ B),
    ← hdiff] at hab
  apply lt_of_mul_lt_mul_right (a := (2:ℝ)^(e x).val)
  · calc
      |x.val-z.val| * B * 2^(e x).val =
          |x.val-z.val| * 2^(e x).val * B := by ring
      _ < 1 := hab
      _ ≤ _ := (he x).1
  · positivity

/-- Apply the width chosen in the paper, measured from the anchor's nearer endpoint. -/
theorem recover_from_relative_cluster {k s : ℕ} (u : Fin (s+1) ↪ Fin k)
    (g : ℝ[X]) (hd : g.natDegree ≤ s) (y : Fin k → ℝ)
    (hfract : ∀ j : Fin k, Int.fract (g.eval (j.val : ℝ)) = y j)
    (hosc : ∀ j : Fin k, |g.eval (j.val : ℝ) - g.eval ((u 0).val : ℝ)| < 1/4)
    (hpos : 0 < endpointDistance (y (u 0)))
    (hcluster : ∀ a, |y (u a)-y (u 0)| * (8*((s+1:ℕ):ℝ)*(k:ℝ)^s) ≤
       endpointDistance (y (u 0))) :
    ∃ q : ℝ[X], q.natDegree ≤ s ∧ ∀ j : Fin k, q.eval (j.val : ℝ) = y j := by
  let d := endpointDistance (y (u 0))
  let T : ℝ := ((s+1:ℕ):ℝ)*(k:ℝ)^s
  have hk : 1 ≤ k := by have := (u 0).isLt; omega
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos s)
    (one_le_pow₀ (by exact_mod_cast hk))
  have hden : 0 < 8*T := by linarith
  have hhalf : d ≤ 1/2 := by
    change min _ _ ≤ _
    rcases le_total (y (u 0)) (1/2) with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  apply recover_from_cluster u g hd y hfract hosc (w:= d / (8*T))
  · exact div_nonneg hpos.le hden.le
  · apply (div_le_iff₀ hden).mpr
    linarith
  · intro a
    apply (le_div_iff₀ hden).mpr
    simpa only [T, ← mul_assoc, d] using hcluster a
  · change T * (d / (8*T)) < d
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    have : 0 < d*T := mul_pos hpos (by linarith)
    nlinarith

/-- A common refinement of all dyadic subdivisions.  The midpoint is included,
as are both reflections of the endpoint-distance tests.  Repeated cuts are counted once. -/
noncomputable def fineCuts (p B : ℕ) : Finset ℝ :=
  insert (1/2) <| (univ : Finset (Bool × Fin (p+1) × Fin (2*B+2))).image fun t =>
    let a := (t.2.2.val : ℝ) / ((2:ℝ)^t.2.1.val * B)
    if t.1 then a else 1-a

theorem fineCuts_card_le (p B : ℕ) :
    (fineCuts p B).card ≤ 2*((p+1)*(2*B+2))+1 := by
  unfold fineCuts
  refine (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right ?_ _
  exact Finset.card_image_le.trans_eq (by simp)

private theorem fineCuts_mem (p B : ℕ) (e : Fin (p+1)) (b : Fin (2*B+2)) :
    let a := (b.val : ℝ)/((2:ℝ)^e.val * B)
    a ∈ fineCuts p B ∧ 1-a ∈ fineCuts p B := by
  dsimp only
  constructor
  · exact mem_insert_of_mem <| mem_image.mpr ⟨(true,e,b),mem_univ _,rfl⟩
  · exact mem_insert_of_mem <| mem_image.mpr ⟨(false,e,b),mem_univ _,rfl⟩

/-- Equal comparisons to every cut give the relative width estimate on each cell.
Distinguishing equality at a cut also permits either half-open endpoint convention. -/
theorem fineCuts_relative_width {p B : ℕ} (hB : 0 < B) {x z : ℝ}
    (hx : 1 ≤ endpointDistance x * 2^p)
    (hc : ∀ a ∈ fineCuts p B, (x < a ↔ z < a) ∧ (x ≤ a ↔ z ≤ a)) :
    |x-z| * B < endpointDistance x := by
  have hmid : (1/2 : ℝ) ∈ fineCuts p B := mem_insert_self ..
  have hs := (hc _ hmid).2
  have hh : endpointDistance x ≤ 1 := by
    by_cases h : x ≤ 1/2
    · exact (min_le_left x (1-x)).trans (by linarith)
    · exact (min_le_right x (1-x)).trans (by linarith)
  obtain ⟨e,he₁,he₂⟩ := dyadic_band_exists hh hx
  let C : ℝ := 2^e.val * B
  have hp : 0 < C := by dsimp [C]; positivity
  have ht : 0 ≤ endpointDistance x * C := by
    dsimp [C]; rw [← mul_assoc]; exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let n := ⌊endpointDistance x * C⌋₊
  have hn : n ≤ 2*B := by
    apply Nat.floor_le_of_le; push_cast; dsimp [C]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg _)
  have hn₀ := Nat.floor_le ht
  have hn₁ := Nat.lt_floor_add_one (endpointDistance x*C)
  change (n:ℝ) ≤ _ at hn₀
  change endpointDistance x * C < (n:ℝ)+1 at hn₁
  have lowx : (n:ℝ)/C ≤ endpointDistance x := (div_le_iff₀ hp).mpr hn₀
  have hix : endpointDistance x < ((n:ℝ)+1)/C := (lt_div_iff₀ hp).mpr hn₁
  have cuts₀ := fineCuts_mem p B e ⟨n,by omega⟩
  have cuts₁ := fineCuts_mem p B e ⟨n+1,by omega⟩
  change (n:ℝ)/C ∈ _ ∧ 1-(n:ℝ)/C ∈ _ at cuts₀
  change ((n+1:ℕ):ℝ)/C ∈ _ ∧ 1-((n+1:ℕ):ℝ)/C ∈ _ at cuts₁
  rw [Nat.cast_succ] at cuts₁
  have spread : |x-z| < 1/C := by
    by_cases h : x ≤ 1/2
    · have hz := hs.mp h
      rw [endpointDistance, min_eq_left (show x ≤ 1-x by linarith)] at lowx hix
      have hzl : (n:ℝ)/C ≤ z := le_of_not_gt fun hnz =>
        (not_lt_of_ge lowx) ((hc _ cuts₀.1).1.mpr hnz)
      have hzu := (hc _ cuts₁.1).1.mp hix
      rw [add_div] at hix hzu
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · rw [endpointDistance, min_eq_right (show 1-x ≤ x by linarith)] at lowx hix
      have hzl : 1-((n:ℝ)+1)/C < z := lt_of_not_ge fun hnz => by
        have := (hc _ cuts₁.2).2.mpr hnz; linarith
      have hzu := (hc _ cuts₀.2).2.mp (show x ≤ 1-(n:ℝ)/C by linarith)
      rw [add_div] at hzl hix
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hfinal := (lt_div_iff₀ hp).mp spread
  apply lt_of_mul_lt_mul_right (a := (2:ℝ)^e.val)
  · calc
      |x-z| * B * 2^e.val = |x-z| * C := by dsimp [C]; ring
      _ < 1 := hfinal
      _ ≤ _ := he₁
  · positivity

end Erdos190Lower
