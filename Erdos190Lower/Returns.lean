import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

/-! Integer interpolation on return times in a bounded interval. -/

namespace Erdos190Lower
open Finset Polynomial
open scoped BigOperators
noncomputable section

private theorem prod_injective_dvd_factorial {S : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hinj : Set.InjOn f S) (hb : ∀ b ∈ S, 0 < f b ∧ f b ≤ n) :
    (∏ b ∈ S, f b) ∣ n.factorial := by
  have hi : S.image f ⊆ Ico 1 (n+1) := by
    intro x hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    have := hb b hb'
    exact mem_Ico.mpr (by omega)
  have h := prod_dvd_prod_of_subset _ _ id hi
  simpa only [prod_image hinj, id_eq, prod_Ico_id_eq_factorial] using h

/-- Clearing the signed denominators of a Lagrange basis on nodes in `[0,H]`. -/
theorem return_denominator_dvd {S : Finset ℕ} {a H : ℕ} (ha : a ∈ S)
    (hS : ∀ b ∈ S, b ≤ H) :
    (∏ b ∈ S.erase a, ((a:ℤ) - b)) ∣ (H.factorial : ℤ) := by
  let d := fun b : ℕ => ((a:ℤ)-b).natAbs
  have dl {b : ℕ} (h : b < a) : d b = a-b :=
    Int.natAbs_natCast_sub_natCast_of_ge h.le
  have dr {b : ℕ} (h : a < b) : d b = b-a := by
    change ((a:ℤ)-b).natAbs = b-a
    rw [← Int.natAbs_neg, neg_sub]
    exact Int.natAbs_natCast_sub_natCast_of_ge h.le
  have left : (∏ b ∈ (S.erase a).filter (· < a), d b) ∣ a.factorial := by
    apply prod_injective_dvd_factorial
    · intro b hb c hc h
      rw [dl (mem_filter.mp hb).2, dl (mem_filter.mp hc).2] at h
      have := (mem_filter.mp hb).2
      have := (mem_filter.mp hc).2
      omega
    · intro b hb
      have h := (mem_filter.mp hb).2
      rw [dl h]
      omega
  have rightlt {b : ℕ} (hb : b ∈ (S.erase a).filter (fun i => ¬ i < a)) : a < b := by
    have := (mem_filter.mp hb).2
    have := (mem_erase.mp (mem_filter.mp hb).1).1
    omega
  have right : (∏ b ∈ (S.erase a).filter (fun i => ¬ i < a), d b) ∣ (H-a).factorial := by
    apply prod_injective_dvd_factorial
    · intro b hb c hc h
      have h₁ := rightlt hb
      have h₂ := rightlt hc
      rw [dr h₁, dr h₂] at h
      omega
    · intro b hb
      have h := rightlt hb
      have := hS b (mem_erase.mp (mem_filter.mp hb).1).2
      rw [dr h]
      omega
  apply Int.natAbs_dvd_natAbs.mp
  change Int.natAbsHom (∏ b ∈ S.erase a, ((a:ℤ)-b)) ∣ H.factorial
  rw [map_prod]
  change (∏ b ∈ S.erase a, d b) ∣ H.factorial
  rw [← prod_filter_mul_prod_filter_not _ (· < a) d]
  exact (Nat.mul_dvd_mul left right).trans (Nat.factorial_mul_factorial_dvd_factorial (hS a ha))

private theorem eval_return_basis (S : Finset ℕ) (i : ℕ) (x : ℤ) :
    (Lagrange.basis S (fun j : ℕ => (j : ℝ)) i).eval (x : ℝ) =
    (∏ b ∈ S.erase i, ((x : ℝ)-b)) / (∏ b ∈ S.erase i, ((i : ℝ)-b)) := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, div_eq_mul_inv,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]

/-- At every integer time the factorial multiple of each return basis function is integral. -/
theorem factorial_mul_eval_basis_integral {S : Finset ℕ} {i H : ℕ} (hi : i ∈ S)
    (hS : ∀ b ∈ S, b ≤ H) (x : ℤ) :
    ∃ z : ℤ, (H.factorial : ℝ) * (Lagrange.basis S (fun b : ℕ => (b:ℝ)) i).eval (x : ℝ) = z := by
  obtain ⟨c,hc⟩ := return_denominator_dvd hi hS
  let n := ∏ b ∈ S.erase i, (x - (b:ℤ))
  refine ⟨c*n, ?_⟩
  have hn : (∏ b ∈ S.erase i, ((i : ℝ)-b)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    apply sub_ne_zero.mpr
    exact_mod_cast (mem_erase.mp hb).1.symm
  have hc' : (H.factorial : ℝ) = (∏ b ∈ S.erase i, ((i:ℝ)-b)) * c := by exact_mod_cast hc
  rw [eval_return_basis, hc']
  dsimp [n]
  push_cast
  field_simp

/-- For integer nodes the basis denominators have absolute value at least one. -/
theorem abs_eval_return_basis_le {S : Finset ℕ} {i : ℕ} (hi : i ∈ S)
    (x : ℤ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j ∈ S, |(x:ℝ) - j| ≤ B) :
    |(Lagrange.basis S (fun j : ℕ => (j : ℝ)) i).eval (x : ℝ)| ≤ B ^ (S.card-1) := by
  rw [eval_return_basis, abs_div, Finset.abs_prod, Finset.abs_prod]
  have hd : 1 ≤ ∏ b ∈ S.erase i, |(i:ℝ)-b| := by
    apply Finset.one_le_prod
    intro b h
    have hne : (i:ℤ) - (b:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp h).1.symm)
    exact_mod_cast Int.one_le_abs hne
  apply (div_le_iff₀ (by linarith : 0 < ∏ b ∈ S.erase i, |(i:ℝ)-b|)).mpr
  calc
    _ ≤ ∏ _b ∈ S.erase i, B := prod_le_prod (fun _ _ => abs_nonneg _) (fun b h => hb b (mem_of_mem_erase h))
    _ = B ^ (S.card - 1) := by rw [prod_const, card_erase_of_mem hi]
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg hB _) hd

private theorem eval_return_interpolate (S : Finset ℕ) (u : ℕ → ℝ) (x : ℝ) :
    ((Lagrange.interpolate S (fun j : ℕ => (j:ℝ))) u).eval x =
      ∑ i ∈ S, u i * (Lagrange.basis S (fun j : ℕ => (j:ℝ)) i).eval x := by
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]

/-- Interpolating integer data on any subset of the times in `[0,H]` gives
integer values at every integer time after multiplication by `H!`. -/
theorem factorial_mul_eval_interpolate_integral {S : Finset ℕ} {H : ℕ}
    (hS : ∀ i ∈ S, i ≤ H) (z : ℕ → ℤ) (x : ℤ) :
    ∃ n : ℤ, (H.factorial : ℝ) *
      ((Lagrange.interpolate S (fun j : ℕ => (j:ℝ))) (fun i => (z i:ℝ))).eval (x:ℝ) = n := by
  classical
  choose! f hf using fun (i : ℕ) (hi : i ∈ S) => factorial_mul_eval_basis_integral hi hS x
  refine ⟨∑ i ∈ S, z i * f i, ?_⟩
  rw [eval_return_interpolate, Finset.mul_sum]
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [← hf i hi]
  ring

/-- Error amplification for Lagrange interpolation on short integer return times. -/
theorem abs_eval_return_interpolate_le {S : Finset ℕ} {u : ℕ → ℝ} {ε B : ℝ}
    (hu : ∀ i ∈ S, |u i| ≤ ε) (x : ℤ) (hB : 0 ≤ B)
    (hb : ∀ i ∈ S, |(x : ℝ) - i| ≤ B) :
    |((Lagrange.interpolate S (fun j : ℕ => (j : ℝ))) u).eval (x : ℝ)| ≤
      S.card * (ε * B ^ (S.card-1)) := by
  rw [eval_return_interpolate]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, ε * B ^ (S.card-1) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hu i hi) (abs_eval_return_basis_le hi x hB hb) (abs_nonneg _) ((abs_nonneg _).trans (hu i hi))
    _ = _ := by simp

/-- The error polynomial after clearing integer return data. It represents the
scaled polynomial modulo one at every integer time. Its bound is uniform at
times within distance `B` of all return nodes, including negative times. -/
theorem small_return_representative {S : Finset ℕ} {H : ℕ} {A : ℝ[X]} {ε : ℝ}
    (hS : ∀ i ∈ S, i ≤ H) (hA : A.degree < S.card)
    (z : ℕ → ℤ) (e : ℕ → ℝ) (hdata : ∀ i ∈ S, A.eval (i:ℝ) = (z i : ℝ) + e i)
    (he : ∀ i ∈ S, |e i| ≤ ε) :
    ∃ E : ℝ[X], E.degree < S.card ∧
      (∀ x : ℤ, ∃ n : ℤ, (H.factorial : ℝ) * A.eval (x:ℝ) = (n:ℝ) + E.eval (x:ℝ)) ∧
      ∀ (x : ℤ) (B : ℝ), 0 ≤ B → (∀ i ∈ S, |(x:ℝ) - i| ≤ B) →
        |E.eval (x:ℝ)| ≤ S.card * ((H.factorial:ℝ) * ε * B ^ (S.card-1)) := by
  let v := fun i : ℕ => (i:ℝ)
  have hv : Set.InjOn v S := by
    intro a _ b _ h
    change (a : ℝ) = (b : ℝ) at h
    exact_mod_cast h
  let E := (Lagrange.interpolate S v) (fun i => (H.factorial:ℝ) * e i)
  refine ⟨E, Lagrange.degree_interpolate_lt _ hv, ?_, ?_⟩
  · intro x
    obtain ⟨n,hn⟩ := factorial_mul_eval_interpolate_integral hS z x
    refine ⟨n, ?_⟩
    have ha := Lagrange.eq_interpolate_of_eval_eq (fun i => (z i : ℝ) + e i) hv hA hdata
    rw [ha, ← hn]
    simp only [E, v, eval_return_interpolate, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  · intro x B hB hb
    apply abs_eval_return_interpolate_le (u := fun i => (H.factorial:ℝ) * e i) _ x hB hb
    intro i hi
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ H.factorial)]
    exact mul_le_mul_of_nonneg_left (he i hi) (by positivity)

end
end Erdos190Lower
