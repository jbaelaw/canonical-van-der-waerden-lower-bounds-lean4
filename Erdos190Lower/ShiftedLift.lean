import Erdos190Lower.DegreeLift
import Erdos190Lower.Digits
import Mathlib.Data.Nat.Prime.Factorial

namespace Erdos190Lower
open Polynomial

/-- The representative property from Lemma 3.1, restricted to the nonconstant
sampled polynomials used by the lift. Coordinates are indexed from `1` through `D`. -/
def HasShiftedRepresentatives {k s q D l : ℕ} (τ : ℝ) (b₁ b₂ : Fin (q^D) → Bool) : Prop :=
  ∀ (p : Polynomial ℝ) (x : Fin k → Fin (q^D)), 0 < p.natDegree → p.natDegree ≤ s →
    (∀ t, p.eval (t.val : ℝ) = (x t).val) →
    (∀ t u, b₁ (x t) = b₁ (x u)) → (∀ t u, b₂ (x t) = b₂ (x u)) →
    ∀ i : Fin D, ∃ z : Polynomial ℝ, z.natDegree ≤ s ∧
      ∀ t, z.eval (t.val : ℝ) = shiftedCoord q l (x t).val (i.val+1) τ

/-- The two-bit representative property lifts an avoiding coloring from `[M')` to
`[q^D)`, using the paper's shifted fractional coordinates and ordinary squared digit norm. -/
theorem degreeLift_of_shifted_representatives {k s q D l M' r : ℕ}
    (hs : s < k) (hq : 0 < q) (hl : l.Coprime q) (hM : D*q^2 < M')
    (b₁ b₂ : Fin (q^D) → Bool)
    (hr : HasShiftedRepresentatives (k := k) (s := s) (l := l) (1/(2*(q:ℝ)^D)) b₁ b₂)
    (c' : Fin M' → Fin r) (hc' : Avoids k (2*s) M' c') :
    ∃ c : Fin (q^D) → Fin (4*r), Avoids k s (q^D) c := by
  let τ : ℝ := 1/(2*(q:ℝ)^D)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD : (1 : ℝ) ≤ (q:ℝ)^D := one_le_pow₀ hq1
  have hτ1 : τ ≤ 1 := by dsimp [τ]; apply (div_le_iff₀ (by positivity)).2; linarith
  refine degreeLift_of_digit_representatives hs _ (shiftedDigits_injective hq hl)
    (fun _ _ ↦ shiftedDigit_lt hq) hM b₁ b₂ ?_ c' hc'
  intro p x hp hp' hx h₁ h₂ i
  have reps := hr p x hp hp' hx h₁ h₂
  obtain ⟨A, hA, hvalA⟩ := reps i
  have prev : ∃ B : Polynomial ℝ, B.natDegree ≤ s ∧
      ∀ t, B.eval (t.val : ℝ) = shiftedCoord q l (x t).val i.val τ := by
    rcases i with ⟨j, hj⟩
    cases j with
    | zero =>
      exact ⟨C (1-τ), by simp, fun t ↦ by simpa only [eval_C] using (shiftedCoord_zero hτ hτ1).symm⟩
    | succ j => exact reps ⟨j, by omega⟩
  obtain ⟨B, hB, hvalB⟩ := prev
  refine ⟨C (q:ℝ)*A - B + C (((q:ℝ)-1)*τ), ?_, ?_⟩
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans hA) hB)) (by rw [natDegree_C]; omega))
  · intro t
    have hpow : (q:ℝ)^(i.val+1) ≤ (q:ℝ)^D := pow_le_pow_right₀ hq1 i.isLt
    have hτq : τ ≤ 1 / (q:ℝ)^(i.val+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    simpa [hvalA, hvalB, τ] using
      (shiftedDigit_eq (l := l) (n := (x t).val) hq hτ hτq).symm

/-- For the paper's factorial multiplier, the required coprimality follows from `H₀ < q`. -/
theorem degreeLift_factorial {k s q D H₀ M' r : ℕ} (hs : s < k) (hq : q.Prime)
    (hH : H₀ < q) (hM : D*q^2 < M') (b₁ b₂ : Fin (q^D) → Bool)
    (hr : HasShiftedRepresentatives (k := k) (s := s) (l := H₀.factorial)
      (1/(2*(q:ℝ)^D)) b₁ b₂) (c' : Fin M' → Fin r) (hc' : Avoids k (2*s) M' c') :
    ∃ c : Fin (q^D) → Fin (4*r), Avoids k s (q^D) c :=
  degreeLift_of_shifted_representatives hs hq.pos (hq.coprime_factorial_of_lt hH).symm hM b₁ b₂ hr c' hc'

end Erdos190Lower
