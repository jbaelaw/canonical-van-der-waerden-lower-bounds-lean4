import Erdos190Lower.NormalizedOrbit
import Erdos190Lower.BoxCoefficients
import Mathlib.Data.Fintype.CardEmbedding

open Polynomial
open scoped Polynomial

namespace Erdos190Lower

/-- Choice of anchor, independent return rows, pivot columns, and coordinate
bins determining the centers of the admissible floor windows. -/
abbrev GlobalCode (k s r m F D : ℕ) :=
  Fin k × (Fin r → Fin k × Fin k) × (Fin r ↪ Fin s) ×
  (Fin D → (Fin ((s+1)*k^s + 1) × BoxParameterCode r m ((s+1)*k^s) F))

theorem globalCode_card_le (k s r m F D : ℕ) (hrs : r ≤ s) (hs : 1 ≤ s) :
    Fintype.card (GlobalCode k s r m F D) ≤ k * (k^2)^r * s^s *
      ((((s+1)*k^s+1) * (2*((s+1)*k^s)+1)^r * F^m)^D) := by
  have he : Fintype.card (Fin r ↪ Fin s) ≤ s^s := by
    have h := Fintype.card_le_of_injective (fun e : Fin r ↪ Fin s => (e : Fin r → Fin s))
      DFunLike.coe_injective
    exact (by simpa using h : Fintype.card (Fin r ↪ Fin s) ≤ s^r).trans
      (Nat.pow_le_pow_right hs hrs)
  simp only [GlobalCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_two, Nat.mul_assoc]
  gcongr

/-- Absolute integer part of the normalized polynomial at an anchor time. -/
noncomputable def globalAnchorBin (k s : ℕ) (p : ℝ[X]) (j : Fin k) : Fin ((s+1)*k^s+1) := by
  refine ⟨⌊(reducedPoly s p).eval (j.val:ℝ)⌋.toNat, ?_⟩
  have h := (eval_reducedPoly_bounds s k p j).2
  have hh : ⌊(reducedPoly s p).eval (j.val:ℝ)⌋ ≤ (((s+1)*k^s : ℕ) : ℤ) :=
    by
      have hu : (⌊(reducedPoly s p).eval (j.val:ℝ)⌋ : ℝ) ≤ (((s+1)*k^s : ℕ) : ℝ) :=
        (Int.floor_le _).trans (by exact_mod_cast h)
      exact_mod_cast hu
  omega

theorem globalAnchorBin_eq_imp {k s : ℕ} (p q : ℝ[X]) (j : Fin k)
    (h : globalAnchorBin k s p j = globalAnchorBin k s q j) :
    ⌊(reducedPoly s p).eval (j.val:ℝ)⌋ = ⌊(reducedPoly s q).eval (j.val:ℝ)⌋ := by
  have he := congrArg Fin.val h
  change ⌊(reducedPoly s p).eval (j.val:ℝ)⌋.toNat = ⌊(reducedPoly s q).eval (j.val:ℝ)⌋.toNat at he
  have h₁ := Int.floor_nonneg.mpr (eval_reducedPoly_bounds s k p j).1
  have h₂ := Int.floor_nonneg.mpr (eval_reducedPoly_bounds s k q j).1
  omega

end Erdos190Lower
