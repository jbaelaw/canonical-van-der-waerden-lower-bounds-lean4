import Erdos190Lower.GlobalCode
import Erdos190Lower.GlobalWindow
import Erdos190Lower.PivotSplit
import Erdos190Lower.WordCover
import Erdos190Lower.CountBudget

namespace Erdos190Lower
open Matrix Polynomial Finset
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The selected square minor, written over the integers, is nonsingular and
each selected pair is a return of the original word. -/
theorem selectReturnRows {k s m r : ℕ} {B : Type*} (w : Fin k → B)
    (hr : r + m = s)
    (hm : Module.finrank ℝ (collisionSpace s (fun i : Fin k => (i.val:ℝ)) w) = m) :
    ∃ (rows : Fin r → Fin k × Fin k) (cols : Fin r ↪ Fin s),
      (∀ i, w (rows i).1 = w (rows i).2) ∧
      ((returnRows s rows).submatrix id cols).det ≠ 0 := by
  classical
  let M := collisionMatrix s (fun i : Fin k => (i.val:ℝ)) w
  have he : r = M.rank := by
    have h := collisionMatrix_rank_add (s := s) (fun i : Fin k => (i.val:ℝ)) w
    change M.rank + _ = _ at h
    rw [hm] at h
    omega
  subst r
  obtain ⟨rows, cols, hdet⟩ := rank_minor M
  let U := fun i => (rows i).val
  refine ⟨U, cols, fun i => (rows i).property, ?_⟩
  intro hz
  apply hdet
  let A := (returnRows s U).submatrix id cols
  have hcast : (A.det : ℝ) = (A.map (Int.cast : ℤ → ℝ)).det := Int.cast_det A
  have hmap : A.map (Int.cast : ℤ → ℝ) = M.submatrix rows cols := by
    ext i j
    simp [A, U, M, Matrix.submatrix, collisionMatrix, returnRows]
  rw [← hmap, ← hcast, show A.det = 0 from hz, Int.cast_zero]

private def axisCode {k s r m F : ℕ} (hr : r+m=s) (hF : 0<F)
    (anchor : Fin k) (rows : Fin r → Fin k × Fin k) (e : Fin r ↪ Fin s) (p : ℝ[X]) :
    Fin ((s+1)*k^s+1) × BoxParameterCode r m ((s+1)*k^s) F :=
  let q := reducedPoly s p
  (globalAnchorBin k s p anchor,
   boxParameterCode hF (integerReturns rows q) (integerReturns_bound rows p)
    (fun j => higherCoeffs s q (freeColumns e hr j))
    (fun j => reducedPoly_coeff_bounds s p ((freeColumns e hr j).val+1)))

private structure Witness {k s r m F D : ℕ} (hr : r+m=s) (hF : 0<F)
    (β : Fin D → Fin F) (w : Fin k → Fin D → Fin F) (c : GlobalCode k s r m F D) where
  poly : Fin D → ℝ[X]
  word : w = wordOf k F hF (fun i => reducedPoly s (poly i))
  anchor : w c.1 = β
  returns : ∀ j, w (c.2.1 j).1 = w (c.2.1 j).2
  nonsingular : ((returnRows s c.2.1).submatrix id c.2.2.1).det ≠ 0
  axes : ∀ i, c.2.2.2 i = axisCode hr hF c.1 c.2.1 c.2.2.1 (poly i)

private theorem exists_code {k s r m F D : ℕ} (hr : r+m=s) (hF : 0<F)
    (β : Fin D → Fin F) (w : Fin k → Fin D → Fin F) (hw : IsBoxWord s hF w)
    (hc : ∃ i, w i = β)
    (hm : Module.finrank ℝ (collisionSpace s (fun i : Fin k => (i.val:ℝ)) w) = m) :
    ∃ c : GlobalCode k s r m F D, Nonempty (Witness hr hF β w c) := by
  obtain ⟨p,hp,hword⟩ := hw
  obtain ⟨o,ho⟩ := hc
  obtain ⟨rows, cols, hrows, hd⟩ := selectReturnRows w hr hm
  let c : GlobalCode k s r m F D := (o, rows, cols, fun i => axisCode hr hF o rows cols (p i))
  refine ⟨c, ⟨⟨p, ?_, ho, hrows, hd, fun _ => rfl⟩⟩⟩
  rw [hword]
  funext j i
  apply Fin.ext
  change boxIndex F _ = boxIndex F _
  unfold boxIndex
  rw [show Int.fract ((reducedPoly s (p i)).eval (j.val:ℝ)) =
      Int.fract ((p i).eval (j.val:ℝ)) by
        simpa only [Int.cast_natCast] using fract_eval_reducedPoly s (p i) (hp i) (j.val:ℤ)]

private theorem axis_diameter {k s r m F D : ℕ} (hr : r+m=s) (hF : 0<F)
    {β : Fin D → Fin F} {c : GlobalCode k s r m F D}
    {w w' : Fin k → Fin D → Fin F}
    (P : Witness hr hF β w c) (Q : Witness hr hF β w' c) (i : Fin D) (j : Fin k) :
    |(F:ℝ)*((reducedPoly s (P.poly i)).eval (j.val:ℝ) -
      (reducedPoly s (Q.poly i)).eval (j.val:ℝ))| ≤
      ((1 + s*(k+1)^s*(1+r*(r.factorial*((k+1)^s)^r)*(2+m*(k+1)^s)) : ℕ) : ℝ) := by
  let p := reducedPoly s (P.poly i)
  let q := reducedPoly s (Q.poly i)
  let H := (k+1)^s
  have Hpos : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from Nat.pow_pos (Nat.succ_pos k))
  have Hbound : k^s ≤ H := Nat.pow_le_pow_left (by omega) _
  have hcap (u v) : |((returnRows s c.2.1 u v : ℤ):ℝ)| ≤ H :=
    (returnRows_abs c.2.1 u v).trans (by exact_mod_cast Hbound)
  have hrows {u : Fin k → Fin D → Fin F} (T : Witness hr hF β u c) (l : Fin r) :
      boxIndex F ((reducedPoly s (T.poly i)).eval ((c.2.1 l).2.val:ℝ)) =
      boxIndex F ((reducedPoly s (T.poly i)).eval ((c.2.1 l).1.val:ℝ)) := by
    have e := congrArg (fun x : Fin D → Fin F => (x i).val) (T.returns l).symm
    rwa [T.word] at e
  have he := (P.axes i).symm.trans (Q.axes i)
  have ha := congrArg Prod.fst he
  have hz := globalAnchorBin_eq_imp (P.poly i) (Q.poly i) c.1 ha
  have hb := congrArg (fun v : Fin D → Fin F => (v i).val) (P.anchor.trans Q.anchor.symm)
  rw [P.word,Q.word] at hb
  have hbc := anchor_close hF hb hz
  have hh := congrArg Prod.snd he
  have heq := boxParameterCode_eq_imp hF _ _
    (integerReturns_bound c.2.1 (P.poly i)) (integerReturns_bound c.2.1 (Q.poly i)) _ _
    (fun t => reducedPoly_coeff_bounds s (P.poly i) ((freeColumns c.2.2.1 hr t).val+1))
    (fun t => reducedPoly_coeff_bounds s (Q.poly i) ((freeColumns c.2.2.1 hr t).val+1)) hh
  obtain ⟨heZ, heFree⟩ := heq
  have hp := reducedPoly_natDegree_le s (P.poly i)
  have hq := reducedPoly_natDegree_le s (Q.poly i)
  have hcont := coefficient_box_diameter (returnRows s c.2.1) c.2.2.1 hr P.nonsingular
    Hpos hcap (higherCoeffs s p) (higherCoeffs s q) (integerReturns c.2.1 p)
    (row_residual hF c.2.1 p hp (hrows P)) (by rw [heZ]; exact row_residual hF c.2.1 q hq (hrows Q))
    heFree
  apply global_sample_window hF c.1 p q hp hq hbc _ Hbound j
  intro t
  exact (hcont t).trans (global_pivot_factor (r := r) (m := m) (H := H) (F := F) hF)

/-- A uniform cardinality estimate for any family of genuine box words with a
common visited box and fixed collision dimension. The grid width enters with
exponent exactly mD. All other factors are independent of F. -/
theorem global_words_card_explicit {k s m r F D : ℕ} (hs : 1 ≤ s) (hr : r+m=s) (hF : 0<F)
    (W : Finset (Fin k → Fin D → Fin F)) (β : Fin D → Fin F)
    (hw : ∀ w ∈ W, IsBoxWord s hF w)
    (hc : ∀ w ∈ W, ∃ j, w j = β)
    (hm : ∀ w ∈ W, Module.finrank ℝ (collisionSpace s (fun i : Fin k => (i.val:ℝ)) w) = m) :
    let H := (k+1)^s
    let Z := (s+1)*k^s
    let R := 1 + s*H*(1+r*(r.factorial*H^r)*(2+m*H))
    W.card ≤ k*(k^2)^r*s^s * (((Z+1)*(2*Z+1)^r*F^m)
      * ((s+2)*(k*(2*R+1)+1)^(s+1)))^D := by
  classical
  let H := (k+1)^s
  let Z := (s+1)*k^s
  let R := 1 + s*H*(1+r*(r.factorial*H^r)*(2+m*H))
  have hex (w : W) := exists_code hr hF β w.val (hw w.val w.property) (hc w.val w.property) (hm w.val w.property)
  let C := GlobalCode k s r m F D
  let code (w : W) : C := (hex w).choose
  let cert (w : W) : Witness hr hF β w.val (code w) := (hex w).choose_spec.some
  let P (w : W) (i : Fin D) := reducedPoly s ((cert w).poly i)
  have hword (w : W) (j : Fin k) (i : Fin D) :
      (w.val j i).val = boxIndex F ((P w i).eval (j.val:ℝ)) :=
    congrArg (fun f : Fin k → Fin D → Fin F => (f j i).val) (cert w).word
  have hwin (w v : W) (h : code w = code v) (j : Fin k) (i : Fin D) :
      |(F:ℝ)*((P w i).eval (j.val:ℝ) - (P v i).eval (j.val:ℝ))| ≤ (R:ℝ) := by
    have aux {c₁ c₂ : GlobalCode k s r m F D} (h : c₁ = c₂)
        (u : Witness hr hF β w.val c₁) (v' : Witness hr hF β v.val c₂) :
        |(F:ℝ)*((reducedPoly s (u.poly i)).eval (j.val:ℝ) -
          (reducedPoly s (v'.poly i)).eval (j.val:ℝ))| ≤ (R:ℝ) := by
      subst c₂
      exact axis_diameter hr hF u v' i j
    exact aux h (cert w) (cert v)
  have hc0 := word_cover_card_le hF W code P (fun w i => reducedPoly_natDegree_le s _) hword hwin
  refine hc0.trans ((Nat.mul_le_mul_right _ (globalCode_card_le k s r m F D (by omega) hs)).trans ?_)
  apply le_of_eq
  rw [mul_pow _ ((s+2)*(k*(2*R+1)+1)^(s+1))]
  simp only [Nat.mul_assoc]

/-- The global word count of Lemma 2.2, with an explicit absolute constant. -/
theorem global_words_card_le {k s m F D : ℕ} (hk : 4 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hD : 1 ≤ D) (hF : 0 < F) (W : Finset (Fin k → Fin D → Fin F)) (β : Fin D → Fin F)
    (hw : ∀ w ∈ W, IsBoxWord s hF w)
    (hc : ∀ w ∈ W, ∃ j, w j = β)
    (hm : ∀ w ∈ W, Module.finrank ℝ (collisionSpace s (fun i : Fin k => (i.val:ℝ)) w) = m) :
    W.card ≤ F^(m*D)*k^(200*(s+1)^3*D) := by
  obtain h | ⟨w,hw'⟩ := W.eq_empty_or_nonempty
  · simp [h]
  have hcM := collisionMatrix_rank_add (s := s) (fun i : Fin k => (i.val:ℝ)) w
  rw [hm w hw'] at hcM
  let r := s-m
  have hr : r+m=s := by dsimp [r]; omega
  apply (global_words_card_explicit hs hr hF W β hw hc hm).trans
  apply global_count_envelope hk hsk hr hD (le_refl _) _ (le_refl _)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) s)
end
end Erdos190Lower
