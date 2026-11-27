import Erdos190Lower.Definitions
import Erdos190Lower.FiniteColoring
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Erdos190Lower

open Finset Polynomial
open scoped Classical

private def PolyWord (k s M : ℕ) (x : Fin k → Fin M) : Prop :=
  ∃ p : Polynomial ℝ, 0 < p.natDegree ∧ p.natDegree ≤ s ∧
    ∀ i, p.eval (i.val : ℝ) = (x i).val

private theorem natNodes_inj (n : ℕ) :
    Function.Injective (fun i : Fin n => (i.val : ℝ)) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

private theorem words_card {k s M : ℕ} (hs : s < k) :
    (univ.filter (PolyWord k s M)).card ≤ M ^ (s + 1) := by
  classical
  let W := univ.filter (PolyWord k s M)
  let restrict (x : W) (i : Fin (s+1)) : Fin M := x.val (i.castLE hs)
  have inj : Function.Injective restrict := by
    intro x y hxy
    obtain ⟨p, -, hp, hx⟩ := (mem_filter.mp x.property).2
    obtain ⟨q, -, hq, hy⟩ := (mem_filter.mp y.property).2
    have e : p = q := by
      apply eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin (s+1)))
        (natNodes_inj (s+1)).injOn
      · exact p.degree_le_natDegree.trans_lt (by simpa using (show (p.natDegree : WithBot ℕ) < ↑(s+1) by exact_mod_cast (Nat.lt_succ_of_le hp)))
      · exact q.degree_le_natDegree.trans_lt (by simpa using (show (q.natDegree : WithBot ℕ) < ↑(s+1) by exact_mod_cast (Nat.lt_succ_of_le hq)))
      · intro i _
        change p.eval ((i.castLE hs).val : ℝ) = q.eval ((i.castLE hs).val : ℝ)
        rw [hx, hy]
        exact_mod_cast congrArg Fin.val (congrFun hxy i)
    subst q
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact_mod_cast (hx i).symm.trans (hy i)
  change W.card ≤ _
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective restrict inj

private theorem samples_card {k s M b : ℕ} (hb : (b-1)*s < k)
    {x : Fin k → Fin M} (hx : PolyWord k s M x) : b ≤ (univ.image x).card := by
  classical
  obtain ⟨p, hpn, hps, he⟩ := hx
  have fiber (a : Fin M) : (univ.filter (fun i => x i = a)).card ≤ s := by
    by_contra! hh
    let A := univ.filter (fun i => x i = a)
    have eq : p = C (a.val : ℝ) := by
      apply eq_of_degrees_lt_of_eval_index_eq A (natNodes_inj k).injOn
      · exact p.degree_le_natDegree.trans_lt (by exact_mod_cast (lt_of_le_of_lt hps hh))
      · apply (C (a.val : ℝ)).degree_le_natDegree.trans_lt
        simp only [natDegree_C]
        exact_mod_cast (Nat.zero_lt_of_lt hh)
      · intro i hi
        rw [eval_C, he, (mem_filter.mp hi).2]
    simp [eq] at hpn
  have hcount : k ≤ (univ.image x).card * s := by
    calc
      k = (univ : Finset (Fin k)).card := by simp
      _ = ∑ a ∈ univ.image x, (univ.filter (fun i => x i = a)).card :=
        card_eq_sum_card_image x univ
      _ ≤ ∑ _a ∈ univ.image x, s := sum_le_sum fun a _ => fiber a
      _ = _ := by simp
  by_contra! hn
  exact (Nat.not_le_of_lt hb) (hcount.trans (Nat.mul_le_mul_right s (by omega)))

/-- The finite counting inequality for the initial two-coloring in Theorem 1.1.
Here b may be chosen as the ceiling of k/s. -/
theorem exists_two_color_avoids {k s M b : ℕ} (hs : s < k) (hb : (b-1)*s < k)
    (hcount : M^(s+1)*2 < 2^b) : ∃ c : Fin M → Fin 2, Avoids k s M c := by
  classical
  let W := univ.filter (PolyWord k s M)
  have hw : W.card ≤ M^(s+1) := words_card hs
  obtain ⟨c,hc⟩ := exists_bit_avoiding_large_words W (show 0 < k by omega)
    ((Nat.mul_le_mul_right 2 hw).trans_lt hcount)
  let encode : Bool → Fin 2 := fun u => if u then 1 else 0
  have hinj : Function.Injective encode := by
    rintro (_|_) (_|_) <;> simp [encode]
  refine ⟨encode ∘ c, fun p x hp hd hx hm => ?_⟩
  have hword : PolyWord k s M x := ⟨p,hp,hd,hx⟩
  exact (Nat.not_lt_of_le (samples_card hb hword)) (hc x
    (mem_filter.mpr ⟨mem_univ _, hword⟩) (fun i j => hinj (hm i j)))

/-- The terminal interval and its two-coloring, with an explicit degree budget. -/
theorem terminal_two_color_avoids {k s : ℕ} (hs : 0 < s)
    (hsize : 8 * (s : ℝ) * (s + 1) ≤ Real.sqrt k) :
    ∃ c : Fin ⌊Real.exp (Real.sqrt k)⌋₊ → Fin 2, Avoids k s ⌊Real.exp (Real.sqrt k)⌋₊ c := by
  let r := Real.sqrt k
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0:ℝ) < s := by positivity
  have hrsq : r * r = k := Real.mul_self_sqrt (by positivity)
  have hs_le_r : (s:ℝ) < r := by
    change 8 * (s:ℝ) * (s + 1) ≤ r at hsize
    nlinarith [sq_nonneg (s:ℝ)]
  have hr1 : 1 < r := hs1.trans_lt hs_le_r
  have hk : s < k := by
    have : (s:ℝ) < k := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ r by positivity)]
    exact_mod_cast this
  let b := (k-1)/s + 1
  have hb : (b-1)*s < k := by
    simp only [b, Nat.add_sub_cancel]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have hkb : k ≤ b*s := by
    have := Nat.lt_mul_div_succ (k-1) hs
    change k ≤ ((k-1)/s + 1)*s
    rw [Nat.mul_comm s] at this
    omega
  apply exists_two_color_avoids (b := b) hk hb
  have harea : 8*(s:ℝ)*(s+1)*r ≤ k := by
    rw [← hrsq]; exact mul_le_mul_of_nonneg_right hsize (zero_le_one.trans hr1.le)
  have hb' : (k:ℝ) ≤ (b:ℝ)*s := by exact_mod_cast hkb
  have hbudget : 8*((s:ℝ)+1)*r ≤ b := by
    apply (mul_le_mul_iff_of_pos_right hspos).mp
    nlinarith [harea.trans hb']
  have harg : ((s:ℝ)+1)*r + Real.log 2 < (b:ℝ)*Real.log 2 := by
    have hhalf : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hbhalf := mul_le_mul_of_nonneg_left hhalf.le (show (0:ℝ) ≤ b by positivity)
    nlinarith [Real.log_two_lt_d9, mul_nonneg hspos.le (zero_le_one.trans hr1.le)]
  have hm : (⌊Real.exp r⌋₊ : ℝ) ≤ Real.exp r := Nat.floor_le (Real.exp_pos r).le
  have hpow : (⌊Real.exp r⌋₊ : ℝ)^(s+1) * 2 < (2:ℝ)^b := by
    calc
      _ ≤ (Real.exp r)^(s+1) * 2 := by gcongr
      _ = Real.exp (((s:ℝ)+1)*r + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2:ℝ)), ← Real.exp_nat_mul]
        push_cast
        rfl
      _ < Real.exp ((b:ℝ)*Real.log 2) := Real.exp_lt_exp.mpr harg
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]
  exact_mod_cast hpow

end Erdos190Lower
