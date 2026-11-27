import Erdos190Lower.Representatives
import Erdos190Lower.BoxWords
import Erdos190Lower.TorusFloorWords
import Erdos190Lower.NormalizedOrbit

/-! Counting polynomial words that return to one box at `s+1` specified times. -/
namespace Erdos190Lower
open Polynomial Finset
open scoped BigOperators
noncomputable section

theorem abs_scaled_fract_sub_of_same_box {F : ℕ} {x y : ℝ}
    (h : boxIndex F x = boxIndex F y) : |(F : ℝ) * (Int.fract x - Int.fract y)| ≤ 1 := by
  unfold boxIndex at h
  have hx : 0 ≤ (F : ℝ) * Int.fract x := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
  have hy : 0 ≤ (F : ℝ) * Int.fract y := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
  rw [mul_sub]
  apply le_of_lt ∘ Int.abs_sub_lt_one_of_floor_eq_floor
  rw [← Int.natCast_floor_eq_floor hx, ← Int.natCast_floor_eq_floor hy, h]

/-- With return times, anchor cell, and integer parts at the returns and the anchor fixed,
every pair of lifted orbits stays in the same bounded window at every sampled time. The
cell to which an individual orbit returns need not be specified. -/
theorem return_window {h s F : ℕ} (u : Fin (s+1) ↪ Fin h) (j₀ : Fin h)
    (p q : ℝ[X]) (hp : p.natDegree ≤ s) (hq : q.natDegree ≤ s)
    (rp : ∀ a, boxIndex F (p.eval ((u a).val : ℝ)) = boxIndex F (p.eval ((u 0).val : ℝ)))
    (rq : ∀ a, boxIndex F (q.eval ((u a).val : ℝ)) = boxIndex F (q.eval ((u 0).val : ℝ)))
    (hu : ∀ a, ⌊p.eval ((u a).val : ℝ)⌋ = ⌊q.eval ((u a).val : ℝ)⌋)
    (hcell : boxIndex F (p.eval (j₀.val : ℝ)) = boxIndex F (q.eval (j₀.val : ℝ)))
    (hfloor : ⌊p.eval (j₀.val : ℝ)⌋ = ⌊q.eval (j₀.val : ℝ)⌋) (j : Fin h) :
    |(F:ℝ) * (p.eval (j.val : ℝ) - q.eval (j.val : ℝ))| ≤
      4 * (s+1 : ℕ) * (h:ℝ)^s + 1 := by
  let δ (i : Fin h) := p.eval (i.val : ℝ) - q.eval (i.val : ℝ)
  have diff {x y : ℝ} (hx : ⌊x⌋ = ⌊y⌋) : x - y = Int.fract x - Int.fract y := by
    unfold Int.fract; rw [hx]; ring
  let R := C (F : ℝ) * ((p-q) - C (δ (u 0)))
  have hR : R.natDegree ≤ s := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) (by simp))
  have ev (i : Fin h) : R.eval (i.val : ℝ) = F * (δ i - δ (u 0)) := by simp [R,δ]
  have nod (a : Fin (s+1)) : |R.eval ((u a).val : ℝ)| ≤ 2 := by
    rw [ev]; dsimp only [δ]; rw [diff (hu a), diff (hu 0)]
    have h₁ := abs_le.mp (abs_scaled_fract_sub_of_same_box (rp a))
    have h₂ := abs_le.mp (abs_scaled_fract_sub_of_same_box (rq a))
    rw [abs_le]; constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have both (t : Fin h) := interpolation_sample_abs_le u R hR (by norm_num : (0:ℝ) ≤ 2) nod t
  have hj := both j; have hj₀ := both j₀
  rw [ev,abs_le] at hj hj₀
  have ha : |(F:ℝ)*δ j₀| ≤ 1 := by
    dsimp [δ]; rw [diff hfloor]; exact abs_scaled_fract_sub_of_same_box hcell
  change |(F:ℝ)*δ j| ≤ _
  rw [abs_le] at ha ⊢
  constructor <;> linarith only [hj.1,hj.2,hj₀.1,hj₀.2,ha.1,ha.2]


private theorem floor_mem_center_window {x y : ℝ} {B : ℕ} (h : |x-y| ≤ B) :
    ⌊x⌋ ∈ Icc (⌊y⌋-(B:ℤ)) (⌊y⌋+B) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  refine mem_Icc.mpr ⟨?_,?_⟩
  · rw [← Int.floor_sub_natCast]; exact Int.floor_mono (by linarith)
  · rw [← Int.floor_add_natCast]; exact Int.floor_mono (by linarith)

/-- Explicit scalar count on H sampled times. -/
def scalarReturnBound (H s : ℕ) : ℕ :=
  let B := (s+1)*H^s
  let K := 4*B+1
  (H^(s+1)*H*(B+1)^(s+1)*(B+1)) * ((s+2)*(H*(2*K+1)+1)^(s+1))

/-- Scalar words meeting an anchor and visiting one box at s+1 distinct times.
Both the return times and the return box may depend on the word. -/
theorem scalar_return_words_card_le {H s F : ℕ} (hF : 0 < F) (β : Fin F)
    (W : Finset (Fin H → Fin F))
    (hw : ∀ w ∈ W, (∃ p : ℝ[X], p.natDegree ≤ s ∧
        ∀ j : Fin H, (w j).val = boxIndex F (p.eval (j.val : ℝ))) ∧
      (∃ j, w j = β) ∧ (∃ u : Fin (s+1) ↪ Fin H, ∀ a, w (u a) = w (u 0))) :
    W.card ≤ scalarReturnBound H s := by
  classical
  by_cases hne : W.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  obtain ⟨w₀, hw₀⟩ := hne
  let : Nonempty (Fin H) := ⟨(hw w₀ hw₀).2.1.choose⟩
  let : Nonempty (Fin (s+1) ↪ Fin H) := ⟨(hw w₀ hw₀).2.2.choose⟩
  choose! P hp hpw using fun w hm ↦ (hw w hm).1
  choose! u hu using fun w hm ↦ (hw w hm).2.2
  choose! j₀ hj₀ using fun w hm ↦ (hw w hm).2.1
  let Q w := reducedPoly s (P w)
  have hd w : (Q w).natDegree ≤ s := reducedPoly_natDegree_le _ _
  have hbox w (hm : w ∈ W) j : (w j).val = boxIndex F ((Q w).eval (j.val : ℝ)) := by
    rw [hpw w hm]; unfold boxIndex
    have Hf := fract_eval_reducedPoly s (P w) (hp w hm) (j.val : ℤ)
    simpa only [Int.cast_natCast] using congrArg (fun r : ℝ ↦ ⌊(F:ℝ)*r⌋₊) Hf.symm
  let B := (s+1)*H^s
  let K := 4*B+1
  let fl (w : Fin H → Fin F) (j : Fin H) : Fin (B+1) :=
    ⟨⌊(Q w).eval (j.val:ℝ)⌋₊,by
      have bd := (eval_reducedPoly_bounds s H (P w) j).2
      have hn : (Q w).eval (j.val:ℝ) ≤ (B:ℝ) := by simpa [Q,B] using bd
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le hn)⟩
  have floor_fl w (j : Fin H) : ((fl w j).val : ℤ) = ⌊(Q w).eval (j.val:ℝ)⌋ :=
    Int.natCast_floor_eq_floor (eval_reducedPoly_bounds s H (P w) j).1
  let Tag := (Fin (s+1) → Fin H) × Fin H × (Fin (s+1) → Fin (B+1)) × Fin (B+1)
  let tag (w : Fin H → Fin F) : Tag :=
    ((u w : Fin (s+1) → Fin H), j₀ w, fun a ↦ fl w (u w a), fl w (j₀ w))
  let A := (s+2)*(H*(2*K+1)+1)^(s+1)
  have fiber (v : Tag) : (W.filter (fun w ↦ tag w = v)).card ≤ A := by
    let V := W.filter (fun w ↦ tag w = v)
    change V.card ≤ A
    by_cases hv : V.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hv]
    obtain ⟨w',hw'⟩ := hv
    have hm' := (mem_filter.mp hw').1
    let c (j : Fin H) := ⌊(F:ℝ)*(Q w').eval (j.val:ℝ)⌋
    let R (j : Fin H) := Icc (c j - K) (c j + K)
    have hwin : V.card ≤ (s+2)*((∑ j, (R j).card)+1)^(s+1) := by
      apply box_word_family_card_le _ F hF (fun j : Fin H ↦ (j.val:ℝ))
      intro w hh
      have hm := (mem_filter.mp hh).1
      have eq : tag w = tag w' := (mem_filter.mp hh).2.trans (mem_filter.mp hw').2.symm
      have eu : ∀ a, u w a = u w' a := congrFun (congrArg Prod.fst eq)
      have ej : j₀ w = j₀ w' := congrArg (fun v : Tag ↦ v.2.1) eq
      have ef : ∀ a, fl w (u w a) = fl w' (u w' a) := congrFun (congrArg (fun v : Tag ↦ v.2.2.1) eq)
      have ea : fl w (j₀ w) = fl w' (j₀ w') := congrArg (fun v : Tag ↦ v.2.2.2) eq
      have node (v : Fin H → Fin F) (hv : v ∈ W) a :
          boxIndex F ((Q v).eval ((u v a).val:ℝ)) = boxIndex F ((Q v).eval ((u v 0).val:ℝ)) := by
        rw [← hbox v hv, ← hbox v hv, hu v hv a]
      refine ⟨Q w,hd w,fun j ↦ ⟨?_,hbox w hm j⟩⟩
      apply floor_mem_center_window
      have reach := return_window (u w) (j₀ w) (Q w) (Q w') (hd _) (hd _) (node w hm)
        (fun a ↦ by rw [eu a,eu 0]; exact node w' hm' a)
        (fun a ↦ by rw [← floor_fl, ← floor_fl, ef,eu])
        (by rw [←hbox w hm, ←hbox w' hm',hj₀ w hm, ej,hj₀ w' hm'])
        (by rw [← floor_fl, ← floor_fl, ea,ej]) j
      simpa [K,B,mul_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow,mul_assoc] using reach
    have hR (j : Fin H) : (R j).card = 2*K+1 := by
      change (Icc (c j - K) (c j + K)).card = _
      rw [Int.card_Icc]; omega
    simpa [A,hR] using hwin
  have hcard := card_eq_sum_card_fiberwise (s := W) (t := (univ : Finset Tag)) (f := tag)
    (fun _ _ ↦ mem_univ _)
  calc
    W.card = _ := hcard
    _ ≤ ∑ _ : Tag, A := sum_le_sum (fun v _ ↦ fiber v)
    _ = scalarReturnBound H s := by simp [Tag,A,B,K,scalarReturnBound,Nat.mul_assoc]

end
end Erdos190Lower
