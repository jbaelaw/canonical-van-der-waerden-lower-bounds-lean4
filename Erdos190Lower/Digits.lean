import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! Shifted base-`q` digits and the fractional-part coordinates used in the degree lift. -/
namespace Erdos190Lower

/-- The `i`-th base-`q` digit of `l * n - 1`, with units at `i = 0`.
The subtraction occurs in the integers, so `n = 0` is included. -/
def shiftedDigit (q l n i : ℕ) : ℕ :=
  ((((l : ℤ) * n - 1) / (q : ℤ) ^ i) % (q : ℤ)).toNat

private theorem cast_shiftedDigit {q l n i : ℕ} (hq : 0 < q) :
    (shiftedDigit q l n i : ℤ) = (((l : ℤ) * n - 1) / (q : ℤ)^i) % q :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))

theorem shiftedDigit_lt {q l n i : ℕ} (hq : 0 < q) : shiftedDigit q l n i < q := by
  unfold shiftedDigit
  exact (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))).2
    (Int.emod_lt_of_pos _ (by exact_mod_cast hq))

private theorem telescopingDigits {q : ℕ} (x y : ℤ) (D : ℕ)
    (h : ∀ i < D, (x / (q : ℤ)^i) % q = (y / (q : ℤ)^i) % q) :
    x - y = (q : ℤ)^D * (x / (q : ℤ)^D - y / (q : ℤ)^D) := by
  induction D with
  | zero => simp
  | succ d ih =>
    have hh := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := h d (Nat.lt_succ_self d)
    have hpos : 0 ≤ (q : ℤ)^d := by positivity
    have hx := Int.emod_add_ediv_mul (x / (q : ℤ)^d) q
    have hy := Int.emod_add_ediv_mul (y / (q : ℤ)^d) q
    rw [Int.ediv_ediv_of_nonneg hpos, ← pow_succ] at hx hy
    rw [hstep] at hx
    rw [hh, pow_succ]
    rw [show x / (q : ℤ)^d - y / (q : ℤ)^d =
        (q : ℤ) * (x / ((q : ℤ)^d * q) - y / ((q : ℤ)^d * q)) by
      rw [← pow_succ]; linear_combination -hx + hy]
    ring

theorem shiftedDigits_injective {q l D : ℕ} (hq : 0 < q) (hl : Nat.Coprime l q) :
    Function.Injective (fun n : Fin (q^D) => fun i : Fin D => shiftedDigit q l n.val i.val) := by
  intro a b hab
  have h i (hi : i < D) := congrFun hab ⟨i, hi⟩
  have hd (i : ℕ) (hi : i < D) :
      (((l : ℤ)*b.val-1)/(q : ℤ)^i) % q = (((l : ℤ)*a.val-1)/(q : ℤ)^i) % q := by
    rw [← cast_shiftedDigit hq, ← cast_shiftedDigit hq]; exact_mod_cast (h i hi).symm
  have hdvd : (q : ℤ)^D ∣ ((l : ℤ)*b.val-1) - ((l : ℤ)*a.val-1) :=
    ⟨_, telescopingDigits _ _ D hd⟩
  have hint : (l : ℤ) * a.val ≡ (l : ℤ) * b.val [ZMOD (q : ℤ)^D] := by
    apply Int.modEq_of_dvd; simpa using hdvd
  have hnat : l*a.val ≡ l*b.val [MOD q^D] := Int.natCast_modEq_iff.mp (by simpa using hint)
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_of_coprime ((hl.pow_right D).symm) hnat).eq_of_lt_of_lt a.isLt b.isLt

/-- Fractional part of the shifted base-`q` coordinate. -/
noncomputable def shiftedCoord (q l n i : ℕ) (τ : ℝ) : ℝ :=
  Int.fract ((l : ℝ)*n / (q : ℝ)^i - τ)

private theorem floor_shift_div (m : ℤ) (b : ℕ) (hb : 0 < b) {τ : ℝ}
    (ht : 0 < τ) (htb : τ ≤ 1/(b : ℝ)) :
    ⌊(m : ℝ) / b - τ⌋ = (m - 1) / (b : ℤ) := by
  have hbz : 0 < (b : ℤ) := by exact_mod_cast hb
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  let Q := (m-1)/(b : ℤ)
  let R := (m-1)%(b : ℤ)
  have hsum : R + Q*(b : ℤ) = m-1 := Int.emod_add_ediv_mul _ _
  have hsum' : (R : ℝ) + (Q : ℝ)*(b : ℝ) = (m : ℝ)-1 := by exact_mod_cast hsum
  have hr : 0 ≤ R := Int.emod_nonneg _ hbz.ne'
  have hr' : R + 1 ≤ (b : ℤ) := by have := Int.emod_lt_of_pos (m-1) hbz; dsimp [R]; omega
  have hlo : (0 : ℝ) ≤ R := by exact_mod_cast hr
  have hhi : (R : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hr'
  have ht' : τ * b ≤ 1 := (le_div_iff₀ hbr).mp htb
  have ht'' : 0 < τ * b := mul_pos ht hbr
  apply Int.floor_eq_iff.mpr
  change (Q : ℝ) ≤ (m : ℝ)/b-τ ∧ (m : ℝ)/b-τ < Q+1
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hbr]; nlinarith only [hsum', hlo, ht']
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hbr]; nlinarith only [hsum', hhi, ht'']

theorem shiftedCoord_zero {q l n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    shiftedCoord q l n 0 τ = 1-τ := by
  unfold shiftedCoord Int.fract
  simp only [pow_zero, div_one]
  have hf := floor_shift_div ((l:ℤ)*n) 1 (by decide) hτ (by simpa using hτ1)
  simp at hf
  rw [hf]; push_cast; ring

theorem shiftedDigit_eq {q l n i : ℕ} {τ : ℝ} (hq : 0 < q) (hτ : 0 < τ)
    (hτq : τ ≤ 1 / (q : ℝ)^(i+1)) :
    (shiftedDigit q l n i : ℝ) =
      q * shiftedCoord q l n (i+1) τ - shiftedCoord q l n i τ + ((q : ℝ) - 1)*τ := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqi : 0 < (q : ℝ)^i := by positivity
  have hcomp : (q : ℝ)^i ≤ (q : ℝ)^(i+1) := by rw [pow_succ]; nlinarith
  have hti := hτq.trans (one_div_le_one_div_of_le hqi hcomp)
  have hf (j : ℕ) (hj : τ ≤ 1/(q:ℝ)^j) :
      ⌊(l : ℝ)*n/(q : ℝ)^j - τ⌋ = ((l : ℤ)*n - 1)/(q : ℤ)^j := by
    simpa using floor_shift_div ((l:ℤ)*n) (q^j) (pow_pos hq _) hτ (by simpa using hj)
  have he := Int.emod_add_ediv_mul (((l : ℤ)*n - 1)/(q : ℤ)^i) q
  rw [← cast_shiftedDigit hq, Int.ediv_ediv_of_nonneg (by positivity), ← pow_succ] at he
  have hr : (shiftedDigit q l n i : ℝ) + ((((l : ℤ)*n-1)/(q : ℤ)^(i+1) : ℤ) : ℝ)*(q : ℝ) =
      ((((l : ℤ)*n-1)/(q : ℤ)^i : ℤ) : ℝ) := by exact_mod_cast he
  unfold shiftedCoord Int.fract
  rw [hf i hti, hf (i+1) hτq]
  have hcancel : (q : ℝ) * ((l : ℝ)*n/(q : ℝ)^(i+1)) = (l : ℝ)*n/(q : ℝ)^i := by
    rw [pow_succ]; field_simp
  linear_combination hr - hcancel

end Erdos190Lower
