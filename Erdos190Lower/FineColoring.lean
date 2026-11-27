import Erdos190Lower.BoxCount
import Erdos190Lower.NormalizedOrbit
import Erdos190Lower.FineBudget
import Erdos190Lower.FineMesh
import Erdos190Lower.BitProperties
import Erdos190Lower.FiniteColoring
import Mathlib.Combinatorics.Pigeonhole

namespace Erdos190Lower
namespace FineColoring
open Finset

/-- Comparisons with both sides of every boundary distinguish endpoints exactly. -/
noncomputable def code (S : Finset ℝ) (x : ℝ) : S → Bool × Bool :=
  fun a => (decide (x < a.val), decide (x ≤ a.val))

theorem code_eq_iff (S : Finset ℝ) (x z : ℝ) :
    code S x = code S z ↔ ∀ a ∈ S, (x < a ↔ z < a) ∧ (x ≤ a ↔ z ≤ a) := by
  constructor
  · intro h a ha
    have t := congrFun h ⟨a,ha⟩
    simpa [code, Prod.mk.injEq, decide_eq_decide] using t
  · intro h
    funext a
    simpa [code, Prod.mk.injEq, decide_eq_decide] using h a a.property

private theorem fract_code_eq_of_translates {A : ℕ} (S : Finset ℝ) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ A) (hy : 0 ≤ y ∧ y ≤ A)
    (h : ∀ (n : Fin (A+2)) (a : Option S),
       let z : ℝ := n.val + a.elim 0 Subtype.val
       (x < z ↔ y < z) ∧ (z < x ↔ z < y)) :
    code S (Int.fract x) = code S (Int.fract y) := by
  let n := ⌊x⌋₊
  have hn : n ≤ A := Nat.floor_le_of_le hx.2
  have he : ⌊y⌋₊ = n := by
    apply (Nat.floor_eq_iff hy.1).mpr
    have lo := (h ⟨n,by omega⟩ none).1
    have hi := (h ⟨n+1,by omega⟩ none).1
    simp only [Option.elim, add_zero, Nat.cast_add, Nat.cast_one] at lo hi
    exact ⟨le_of_not_gt (fun hh => (not_lt_of_ge (Nat.floor_le hx.1)) (lo.mpr hh)),
      hi.mp (Nat.lt_floor_add_one x)⟩
  apply (code_eq_iff ..).mpr
  intro a ha
  have ⟨h₁,h₂⟩ := h ⟨n,by omega⟩ (some ⟨a,ha⟩)
  simp only [Option.elim] at h₁ h₂
  simp only [Int.fract, ← natCast_floor_eq_intCast_floor hx.1,
    ← natCast_floor_eq_intCast_floor hy.1, he]
  change (x-n < a ↔ y-n < a) ∧ (x-n ≤ a ↔ y-n ≤ a)
  constructor
  · simpa [sub_lt_iff_lt_add, add_comm] using h₁
  · simpa [sub_le_iff_le_add, add_comm, not_lt] using not_congr h₂

/-- Bounding all words obtained by reducing bounded affine evaluations modulo one
and comparing them with a common finite set of (possibly nonuniform) cuts. -/
theorem bounded_words_card {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Finset ℝ) (A : ℕ) (eval : ι → Module.Dual ℝ V)
    (W : Finset (ι → S → Bool × Bool))
    (hw : ∀ w ∈ W, ∃ α : V, ∀ i, (0 ≤ eval i α ∧ eval i α ≤ A) ∧
        w i = code S (Int.fract (eval i α))) :
    W.card ≤ (Module.finrank ℝ V + 1)^2 *
      (Fintype.card ι * ((A+2)*(S.card+1)) + 1)^(Module.finrank ℝ V) := by
  classical
  choose! X hX using hw
  let T := ι × (Fin (A+2) × Option S)
  let a (r : T) := eval r.1
  let b (r : T) : ℝ := r.2.1.val + r.2.2.elim 0 Subtype.val
  let sig (x : V) : Finset (T × Bool) :=
    univ.filter (fun r => if r.2 then b r.1 < a r.1 x else a r.1 x < b r.1)
  have hb : W.card ≤ (hyperplaneSignatures a b).card := by
    apply card_le_card_of_injOn (fun w => sig (X w))
    · intro w _
      apply mem_filter.mpr
      refine ⟨mem_univ _,X w,fun r => ?_⟩
      rcases r with ⟨r,e⟩
      cases e <;> simp [sig]
    · intro w hw u hu eq
      change sig (X w) = sig (X u) at eq
      funext i
      rw [(hX w hw i).2, (hX u hu i).2]
      apply fract_code_eq_of_translates S (hX w hw i).1 (hX u hu i).1
      intro n c
      let r : T := (i,n,c)
      have lo : (r,false) ∈ sig (X w) ↔ (r,false) ∈ sig (X u) := by rw [eq]
      have hi : (r,true) ∈ sig (X w) ↔ (r,true) ∈ sig (X u) := by rw [eq]
      exact ⟨by simpa [sig, r, a, b] using lo,by simpa [sig, r, a, b] using hi⟩
  exact hb.trans (by simpa [T] using hyperplaneSignatures_card_le a b)

noncomputable def polyWords (k s D : ℕ) (S : Finset ℝ) :
    Finset (Fin k → Fin D → S → Bool × Bool) := by
  classical
  exact univ.filter fun w => ∃ polys : Fin D → Polynomial ℝ, (∀ i, (polys i).natDegree ≤ s) ∧
    ∀ j i, w j i = code S (Int.fract ((polys i).eval (j.val:ℝ)))

theorem polyWords_card_le (k s D P : ℕ) (S : Finset ℝ) (hS : S.card ≤ FineBudget.bins k s P) :
    (polyWords k s D S).card ≤ FineBudget.wordBound k s P D := by
  classical
  let V := (Fin D × Fin (s+1)) → ℝ
  let I := Fin k × Fin D
  let a (i : I) : Module.Dual ℝ V :=
    ∑ h : Fin (s+1), ((i.1.val:ℝ)^h.val) • (LinearMap.proj (i.2,h))
  let flatten : (Fin k → Fin D → S → Bool × Bool) ↪ (I → S → Bool × Bool) :=
    ⟨fun w i => w i.1 i.2, fun {_ _} e => by funext j i; exact congrFun e (j,i)⟩
  let W := (polyWords k s D S).map flatten
  have hw : ∀ w ∈ W, ∃ α : V, ∀ i : I,
      (0 ≤ a i α ∧ a i α ≤ ((s+1)*k^s : ℕ)) ∧ w i = code S (Int.fract (a i α)) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    obtain ⟨polys,hdeg,he⟩ := (mem_filter.mp hv).2
    let α : V := fun ih => Int.fract ((polys ih.1).coeff ih.2.val)
    refine ⟨α,fun i => ?_⟩
    have eva : a i α = (reducedPoly s (polys i.2)).eval (i.1.val:ℝ) := by
      simp only [a, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, α,
        reducedPoly_eval, ← Fin.sum_univ_eq_sum_range, mul_comm]
      rfl
    rw [eva]
    constructor
    · simpa using eval_reducedPoly_bounds s k (polys i.2) i.1
    · change v i.1 i.2 = _
      rw [he]
      congr 1
      simpa using (fract_eval_reducedPoly s (polys i.2) (hdeg _) (i.1.val:ℤ)).symm
  have bound := bounded_words_card S ((s+1)*k^s) a W hw
  simp only [V, I, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, W, card_map] at bound
  apply bound.trans
  unfold FineBudget.wordBound FineBudget.planes
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  calc
    k * D * (((s+1)*k^s+2)*(S.card+1)) ≤
        k * D * (((s+1)*k^s+2)*(FineBudget.bins k s P+1)) := by gcongr
    _ = _ := by ring

private theorem cluster_of_few {k s : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (hs : 0<s) (w : Fin k → X) (h : (univ.image w).card < ⌈(k:ℝ)/s⌉₊) :
    ∃ u : Fin (s+1) ↪ Fin k, ∀ a, w (u a) = w (u 0) := by
  classical
  have hm : (univ.image w).card*s < k := by
    exact_mod_cast (lt_div_iff₀ (by exact_mod_cast hs : (0:ℝ)<s)).mp (Nat.lt_ceil.mp h)
  obtain ⟨v,_,hv⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=univ) (t:=univ.image w) (f:=w) (fun j _ => mem_image_of_mem w (mem_univ _)) (by simpa using hm)
  let T := univ.filter fun j => w j = v
  have hle : Fintype.card (Fin (s+1)) ≤ Fintype.card T := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hv
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hle
  let e := u.trans (Function.Embedding.subtype (· ∈ T))
  refine ⟨e,fun a => ?_⟩
  exact ((mem_filter.mp (u a).property).2).trans ((mem_filter.mp (u 0).property).2).symm

theorem exists_fine_bit {k s D q : ℕ} (l : ℕ) (hq : 0<q) (hs : 0<s)
    (hk : 1 ≤ k) (hM : 2 ≤ q^D)
    (hL : 256 ≤ Real.log k) (hsize : Real.log (Real.log (q^D : ℕ)) ≤ (Real.log k)^2)
    (hsqrt : (s:ℝ) ≤ Real.sqrt k)
    (hD : (D:ℝ) ≤ Real.sqrt k / (((s:ℝ)+1)^2 * (Real.log k)^6)) :
    ∃ b : Fin (q^D) → Bool, FineUnwraps (k:=k) (s:=s) (l:=l) (1/(2*(q:ℝ)^D)) b := by
  classical
  let N := q^D
  let P := FineBudget.levels N
  let B := 8*((s+1)*k^s)
  let S := fineCuts P B
  let τ := 1/(2*(q:ℝ)^D)
  let y (n : Fin (q^D)) (i : Fin D) := shiftedCoord q l n.val (i.val+1) τ
  let lab (n : Fin (q^D)) (i : Fin D) := code S (y n i)
  have hB : 0<B := by dsimp [B]; positivity
  have hS : S.card ≤ FineBudget.bins k s P := by
    have h := fineCuts_card_le P B
    exact h.trans (by unfold FineBudget.bins B; ring_nf; omega)
  have hb := FineBudget.words_fit hk hs hM hL hsize hsqrt hD
  have hw := polyWords_card_le k s D P S hS
  obtain ⟨c,hc⟩ := exists_bit_avoiding_large_words (polyWords k s D S) hk
    ((Nat.mul_le_mul_right 2 hw).trans_lt (by simpa [P,N,Nat.mul_comm 2] using hb))
  refine ⟨fun n => c (lab n), ?_⟩
  intro p x _ hp hx hmono i hg
  let w (j : Fin k) := lab (x j)
  have hwmem : w ∈ polyWords k s D S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i => Polynomial.C ((l:ℝ)/(q:ℝ)^(i.val+1))*p - Polynomial.C τ, ?_,?_⟩
    · intro i
      exact (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_C_mul_le ..).trans hp) (by simp))
    · intro j i
      simp only [w,lab,y,shiftedCoord,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,hx]
      congr 2
      ring
  obtain ⟨u,hu⟩ := cluster_of_few hs w (hc w hwmem hmono)
  obtain ⟨g,hd,hf,ho⟩ := hg
  have hτ : 2*(q:ℝ)^D ≤ (2:ℝ)^P := by simpa [P,N] using FineBudget.mesh_le (pow_pos hq D)
  have hmesh := shiftedCoord_fine_mesh hq i.isLt l (x (u 0)).val P hτ
  apply recover_from_relative_cluster u g hd (fun j => y (x j) i) hf
    (fun j => (ho j (u 0)).trans (by norm_num))
  · have hpos := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hmesh
    exact pos_of_mul_pos_left hpos (by positivity)
  · intro a
    have hcode : code S (y (x (u 0)) i) = code S (y (x (u a)) i) := congrFun (hu a).symm i
    change 1 ≤ endpointDistance (y (x (u 0)) i) * 2^P at hmesh
    have hc := fineCuts_relative_width hB hmesh ((code_eq_iff ..).mp hcode)
    rw [abs_sub_comm] at hc
    simpa [B, mul_assoc] using hc.le

end FineColoring
end Erdos190Lower
