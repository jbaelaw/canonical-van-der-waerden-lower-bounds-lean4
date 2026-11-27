import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos190Lower

/-- The factor counting scalar anchored return words, with the number of sampling
positions denoted by `H`. -/
def returnCodeBudget (H s : ℕ) : ℕ :=
  let B := (s+1)*H^s
  let K := 4*B+1
  (H^(s+1)*H*(B+1)^(s+1)*(B+1))*((s+2)*(H*(2*K+1)+1)^(s+1))

/-- Simplification of the explicit finite encoding for a return of span `h`.
The factor for the common return times may be counted independently in each
coordinate. This still leaves an exponent quadratic in the degree. -/
theorem scalarReturnBudget_core {h s : ℕ} (hh : 2 ≤ h) (hs : s < h) :
    returnCodeBudget (h+1) s ≤ h^(20*(s+1)^2) := by
  let H := h+1
  let S := s+1
  let B := S * H^s
  let K := 4*B+1
  have Spos : 1 ≤ S := by dsimp [S]; omega
  have Sh : S ≤ h := hs
  have Hh : H ≤ h^2 := by dsimp [H]; nlinarith [Nat.mul_le_mul_left h hh]
  have Bbound : B ≤ h^(2*s+1) := by
    change S * H^s ≤ _
    calc
      _ ≤ h * (h^2)^s := by gcongr
      _ = h^(2*s+1) := by rw [←pow_mul, pow_succ]; ac_rfl
  have Bplus : B+1 ≤ h^(2*S) := by
    have one : 1 ≤ h^(2*s+1) := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ h^(2*s+1) * h := by nlinarith [Nat.mul_le_mul_left (h^(2*s+1)) hh]
      _ = h^(2*S) := by rw [←pow_succ]; congr 1
  have cuts : H*(2*K+1)+1 ≤ 32*H*(B+1) := by
    have Hpos : 1 ≤ H := by dsimp [H]; omega
    dsimp [K]; nlinarith [Nat.zero_le (H*B)]
  have bound32 : 32 ≤ h^5 := by simpa using (Nat.pow_le_pow_left hh 5)
  have Ubound : H*(2*K+1)+1 ≤ h^(9*S) := by
    calc
      _ ≤ 32*H*(B+1) := cuts
      _ ≤ h^5*h^2*h^(2*S) := by gcongr
      _ = h^(5+2+2*S) := by rw [←pow_add, ←pow_add]
      _ ≤ h^(9*S) := by apply Nat.pow_le_pow_right (by omega); omega
  have simpS : s+2 ≤ h^2 := by dsimp [H] at Hh; omega
  change (H^S*H*(B+1)^S*(B+1))*((s+2)*(H*(2*K+1)+1)^S) ≤ _
  calc
    _ ≤ ((h^2)^S*h^2*(h^(2*S))^S*h^(2*S))*(h^2*(h^(9*S))^S) := by gcongr
    _ = h^((2*S+2+(2*S)*S+2*S)+(2+(9*S)*S)) := by simp only [pow_mul, pow_add]
    _ ≤ h^(20*S^2) := by
      apply Nat.pow_le_pow_right (by omega)
      nlinarith [Nat.mul_le_mul_left S Spos]

/-- The logarithmic local count for a family on `D` coordinates. -/
theorem returnCode_log_budget {h s D n : ℕ} (hh : 2 ≤ h) (hs : s < h)
    (hn : n ≤ (returnCodeBudget (h+1) s)^D) :
    Real.log (n:ℝ) ≤ 20*(D:ℝ)*((s:ℝ)+1)^2*Real.log (h:ℝ) := by
  have hpow : n ≤ (h^(20*(s+1)^2))^D := hn.trans (Nat.pow_le_pow_left (scalarReturnBudget_core hh hs) D)
  have hlog : 0 ≤ Real.log (h:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [Nat.cast_zero, Real.log_zero]; positivity
  have up : (n:ℝ) ≤ ((h:ℝ)^(20*(s+1)^2))^D := by exact_mod_cast hpow
  have hyp := Real.log_le_log (by exact_mod_cast hnpos) up
  rw [Real.log_pow, Real.log_pow] at hyp
  push_cast at hyp
  linarith only [hyp]

end Erdos190Lower
