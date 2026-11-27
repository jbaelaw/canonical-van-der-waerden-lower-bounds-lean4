import Erdos190Lower.GlobalParameters

namespace Erdos190Lower
open Polynomial Finset
open scoped BigOperators Polynomial

/-- A pair of polynomials in one anchored coefficient class has uniformly close
scaled values, including sample times earlier than the anchor. -/
theorem global_sample_window {k s F B H : ℕ} (hF : 0 < F) (j0 : Fin k)
    (p q : ℝ[X]) (hp : p.natDegree ≤ s) (hq : q.natDegree ≤ s)
    (hanchor : |p.eval (j0.val : ℝ) - q.eval (j0.val : ℝ)| ≤ 1 / (F : ℝ))
    (hcoef : ∀ l : Fin s, |higherCoeffs s p l - higherCoeffs s q l| ≤ (B : ℝ)/(F : ℝ))
    (hH : k^s ≤ H) (j : Fin k) :
    |(F:ℝ) * (p.eval (j.val : ℝ) - q.eval (j.val : ℝ))| ≤ ((1+s*H*B : ℕ) : ℝ) := by
  have hFr : 0 < (F:ℝ) := by exact_mod_cast hF
  let a (l : Fin s) := (j.val:ℝ)^(l.val+1) - (j0.val:ℝ)^(l.val+1)
  let b (l : Fin s) := higherCoeffs s p l - higherCoeffs s q l
  have hdeg (t : Fin k) (l : Fin s) : (t.val:ℝ)^(l.val+1) ≤ H := by
    calc
      _ ≤ (k:ℝ)^(l.val+1) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast t.isLt.le) _
      _ ≤ (k:ℝ)^s := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by have := t.isLt; omega)) l.isLt
      _ ≤ _ := by exact_mod_cast hH
  have hweight (l : Fin s) : |a l| ≤ H := by
    have h1 := hdeg j l; have h2 := hdeg j0 l
    dsimp [a]; rw [abs_le]
    exact ⟨by linarith [show (0:ℝ) ≤ (j.val:ℝ)^(l.val+1) by positivity],
      by linarith [show (0:ℝ) ≤ (j0.val:ℝ)^(l.val+1) by positivity]⟩
  have hsum : |∑ l, a l * b l| ≤ (s:ℝ)*((H:ℝ)*((B:ℝ)/F)) := by
    calc
      _ ≤ ∑ l, |a l * b l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin s, (H:ℝ)*((B:ℝ)/F) := by
        apply sum_le_sum; intro l _
        rw [abs_mul]
        exact mul_le_mul (hweight l) (hcoef l) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hdiff : p.eval (j.val : ℝ) - q.eval (j.val : ℝ) =
      (p.eval (j0.val : ℝ) - q.eval (j0.val : ℝ)) + ∑ l, a l*b l := by
    simp only [eval_eq_constant_add p hp, eval_eq_constant_add q hq, a, b, sub_mul, mul_sub,
      Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_mul, abs_of_pos hFr]
  calc
    _ ≤ F*(|p.eval (j0.val:ℝ)-q.eval (j0.val:ℝ)|+|∑ l,a l*b l|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hFr.le
    _ ≤ F*((1:ℝ)/F + s*(H*((B:ℝ)/F))) :=
      mul_le_mul_of_nonneg_left (add_le_add hanchor hsum) hFr.le
    _ = _ := by push_cast; field_simp

/-- One integer numerator bounds the normalized displacement of both kinds of coefficients. -/
theorem global_pivot_factor {r m H F : ℕ} (_hF : 0 < F) :
    max (1/(F:ℝ))
      ((r:ℝ)*(((r.factorial:ℝ)*(H:ℝ)^r)*((2+(m:ℝ)*H)*(1/(F:ℝ))))) ≤
      ((1+r*(r.factorial*H^r)*(2+m*H):ℕ):ℝ) / F := by
  have h0 : 0 ≤ (1/(F:ℝ)) := by positivity
  have h1 : 0 ≤ ((r:ℝ)*(((r.factorial:ℝ)*(H:ℝ)^r)*((2+(m:ℝ)*H)*(1/(F:ℝ))))) := by positivity
  calc
    _ ≤ 1/(F:ℝ) + ((r:ℝ)*(((r.factorial:ℝ)*(H:ℝ)^r)*((2+(m:ℝ)*H)*(1/(F:ℝ))))) :=
      max_le (le_add_of_nonneg_right h1) (le_add_of_nonneg_left h0)
    _ = _ := by push_cast; ring

end Erdos190Lower
