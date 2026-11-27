/-
The bounded-grid proof adapts the proof of exists_mono_homothetic_copy
in Mathlib.Combinatorics.HalesJewett, copyright (c) 2021 David Wärn,
licensed under Apache 2.0 (see LICENSE.mathlib).
-/
import Erdos190Lower.Definitions
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

namespace Erdos190Lower

/-- The first N nonnegative integers are a translate of the paper's [1,N].
    A coloring by naturals uses at most N colors on the interval. -/
def Canonical (N k : ℕ) : Prop :=
  ∀ c : ℕ → ℕ, ∃ a d : ℕ, 0 < d ∧
    (∀ i : Fin k, a + i.val * d < N) ∧
    ((∀ i j : Fin k, c (a + i.val * d) = c (a + j.val * d)) ∨
      Function.Injective (fun i : Fin k => c (a + i.val * d)))

theorem boundedGrid {M κ : Type} [AddCommMonoid M] [Finite κ] (S : Finset M) :
    ∃ T : Finset M, ∀ C : M → κ, ∃ d > 0, ∃ (b : M) (c : κ),
      ∀ x ∈ S, d • x + b ∈ T ∧ C (d • x + b) = c := by
  classical
  obtain ⟨ι, _, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension S κ
  let f (w : ι → S) : M := ∑ i, (w i : M)
  refine ⟨Finset.univ.image f, ?_⟩
  intro C
  obtain ⟨l, c, hl⟩ := hj (fun w => C (f w))
  let s : Finset ι := {i | l.idxFun i = none}
  let b : M := ∑ i ∈ sᶜ, ((l.idxFun i).map Subtype.val).getD 0
  refine ⟨s.card, Finset.card_pos.mpr ⟨l.proper.choose, by simpa [s] using l.proper.choose_spec⟩,
    b, c, ?_⟩
  intro x hx
  have he : s.card • x + b = f (l ⟨x,hx⟩) := by
    unfold f b
    rw [← Finset.sum_add_sum_compl s]
    congr 1
    · rw [← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by
        have : l.idxFun i = none := by simpa [s] using hi
        rw [l.apply_none _ _ this]
    · apply Finset.sum_congr rfl
      intro i hi
      have hn : l.idxFun i ≠ none := by simpa [s] using hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hn
      simp [← hy, Option.map_some, Option.getD]
  rw [he]
  exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hl _⟩

/-- Finite canonical van der Waerden theorem, by color patterns on a bounded
    two-dimensional Gallai grid (the Prömel–Rödl argument). -/
theorem exists_canonical (k : ℕ) : ∃ N, Canonical N k := by
  classical
  let K := k*k
  let S := Finset.range (K+1) ×ˢ Finset.range (k+1)
  obtain ⟨T,hT⟩ := boundedGrid (κ := Fin k → Fin k → Bool) S
  let N := T.sup (fun z : ℕ × ℕ => z.1 + k * (z.2 + 1)) + 1
  refine ⟨N, fun c => ?_⟩
  let pat (z : ℕ × ℕ) (i j : Fin k) : Bool :=
    decide (c (z.1 + i.val * (z.2+1)) = c (z.1 + j.val * (z.2+1)))
  obtain ⟨D,hD,b,γ,hgrid⟩ := hT pat
  have grid (u v : ℕ) (hu : u ≤ K) (hv : v ≤ k) :
      (D*u+b.1,D*v+b.2) ∈ T ∧ pat (D*u+b.1,D*v+b.2) = γ := by
    obtain ⟨b₁,b₂⟩ := b
    simpa [Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul] using
      hgrid (u,v) (by simp [S, hu, hv])
  have bound (z : ℕ × ℕ) (hz : z ∈ T) (i : Fin k) :
      z.1 + i.val * (z.2+1) < N := by
    exact Nat.lt_succ_of_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _).trans
      (Finset.le_sup (f := fun z : ℕ × ℕ => z.1 + k * (z.2 + 1)) hz))
  let a := D*K+b.1
  let d := b.2+1
  have center : (a,b.2) ∈ T ∧ pat (a,b.2) = γ := by simpa [a] using grid K 0 le_rfl (Nat.zero_le _)
  by_cases hr : Function.Injective (fun i : Fin k => c (a+i.val*d))
  · exact ⟨a,d,by dsimp [d]; omega, fun i => bound (a,b.2) center.1 i, Or.inr hr⟩
  have pair : ∃ x y : Fin k, x < y ∧ c (a+x.val*d) = c (a+y.val*d) := by
    simp only [Function.Injective, not_forall, exists_prop] at hr
    obtain ⟨x,y,h,hne⟩ := hr
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · exact ⟨x,y,hxy,h⟩
    · exact ⟨y,x,hyx,h.symm⟩
  obtain ⟨x,y,hxy,hcol⟩ := pair
  have cc : γ x y = true := by simpa [← center.2,pat,d] using hcol
  have hh (j : Fin k) :
      c (a+x.val*d) = c ((a+y.val*d) + j.val*((y.val-x.val)*D)) ∧
      (a+y.val*d) + j.val*((y.val-x.val)*D) < N := by
    have hu : x.val*j.val ≤ K := Nat.mul_le_mul x.isLt.le j.isLt.le
    let u := K-x.val*j.val
    have hu' : u + x.val*j.val = K := Nat.sub_add_cancel hu
    let z := (D*u+b.1, D*j.val+b.2)
    have hz : z ∈ T ∧ pat z = γ := grid u j.val (Nat.sub_le ..) j.isLt.le
    have col : c (z.1+x.val*(z.2+1)) = c (z.1+y.val*(z.2+1)) := by
      simpa [← hz.2,pat] using cc
    have e₁ : z.1+x.val*(z.2+1) = a+x.val*d := by
      dsimp [z,a,d]; rw [← hu']; ring
    have hsub : y.val-x.val+x.val = y.val := Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp hxy.le)
    have e₂ : z.1+y.val*(z.2+1) = a+y.val*d+j.val*((y.val-x.val)*D) := by
      dsimp [z,a,d]; rw [← hu']; nlinarith only [congrArg (fun t : ℕ => t * (j.val*D)) hsub]
    exact ⟨e₁ ▸ e₂ ▸ col, e₂ ▸ bound z hz.1 y⟩
  exact ⟨a+y.val*d,(y.val-x.val)*D, Nat.mul_pos (Nat.sub_pos_of_lt hxy) hD, fun j => (hh j).2,
    Or.inl fun i j => (hh i).1.symm.trans (hh j).1⟩

open Classical in
noncomputable def H (k : ℕ) := Nat.find (exists_canonical k)

open Classical in
theorem H_canonical (k : ℕ) : Canonical (H k) k := Nat.find_spec (exists_canonical k)

/-- A degree-one-avoiding coloring with fewer than k colors witnesses a strict
lower bound on the least canonical length. -/
theorem length_lt_H_of_avoids {k M r : ℕ} (hr : r < k)
    (c : Fin M → Fin r) (hc : Avoids k 1 M c) : M < H k := by
  classical
  by_contra! h
  let Cn : ℕ → ℕ := fun n => if hn : n < M then (c ⟨n,hn⟩).val else 0
  obtain ⟨a,d,hd,hi,hcan⟩ := H_canonical k Cn
  let x (i : Fin k) : Fin M := ⟨a+i.val*d, (hi i).trans_le h⟩
  have he (i : Fin k) : Cn (a+i.val*d) = (c (x i)).val :=
    dif_pos ((hi i).trans_le h)
  rcases hcan with hm|hi'
  · let p : Polynomial ℝ := Polynomial.C (d:ℝ)*Polynomial.X + Polynomial.C (a:ℝ)
    have hn : p.natDegree = 1 := by
      have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      unfold p; rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hd', Polynomial.natDegree_X]
    apply hc p x (by omega) (by omega)
    · intro i; simp [p,x]; ring
    · intro i j; apply Fin.ext; rw [← he, ← he]; exact hm i j
  · have hinj : Function.Injective (fun i => c (x i)) := by
      intro i j hij; apply hi'; simp only [he,hij]
    have hkr := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hkr
    omega

/-- Exact scope of Theorem 1.1, with an absolute error constant and a single
threshold for all integer progression lengths. -/
def PublishedLowerBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop,
    let L := Real.log (k : ℝ)
    L^2/(16*Real.log 2) - C*L*Real.log L ≤ Real.log (Real.log (H k : ℝ))

end Erdos190Lower
