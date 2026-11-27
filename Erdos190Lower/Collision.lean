import Erdos190Lower.CollisionBlocks
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! The collision-dimension bound (Lemma 2.1). Subtracting the constant
coefficient gives each polynomial modulo constants its unique representative
with zero constant coefficient. -/

namespace Erdos190Lower
open Polynomial
open scoped BigOperators Polynomial

/-- A polynomial has equal values at samples in the same part. -/
def RespectsParts {K : ℕ} {B : Type*} (x : Fin K → ℝ) (part : Fin K → B)
    (p : ℝ[X]) : Prop :=
  ∀ i j, part i = part j → p.eval (x i) = p.eval (x j)

/-- Polynomials constant on each part, of degree at most s, modulo constants,
realized by the unique representative with zero constant coefficient. -/
def collisionSpace {K : ℕ} {B : Type*} (s : ℕ) (x : Fin K → ℝ) (part : Fin K → B) :
    Submodule ℝ ℝ[X] where
  carrier := {p | p.natDegree ≤ s ∧ p.coeff 0 = 0 ∧ RespectsParts x part p}
  zero_mem' := by simp [RespectsParts]
  add_mem' := by
    rintro f g ⟨hf, hf0, hfx⟩ ⟨hg, hg0, hgx⟩
    exact ⟨(natDegree_add_le _ _).trans (max_le hf hg), by simp [hf0, hg0],
      fun i j hij => by simp [eval_add, hfx i j hij, hgx i j hij]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf0, hfx⟩
    exact ⟨(natDegree_smul_le c f).trans hf, by simp [hf0],
      fun i j hij => by simp [eval_smul, hfx i j hij]⟩

private noncomputable def collisionEval {K b s : ℕ} (x : Fin K → ℝ) (part : Fin K → Fin b) :
    collisionSpace s x part →ₗ[ℝ] (Fin K → ℝ) :=
  LinearMap.pi fun i => (leval (x i)).comp (collisionSpace s x part).subtype

private theorem collisionSpace_finite {K b s : ℕ} (x : Fin K → ℝ)
    (hx : Function.Injective x) (part : Fin K → Fin b) (hs : s < K) :
    FiniteDimensional ℝ (collisionSpace s x part) := by
  apply FiniteDimensional.of_injective (collisionEval x part)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  apply Subtype.ext
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i
    exact congrFun hf i
  · simpa using f.property.1.trans_lt hs

private noncomputable def blockEval {K b s a : ℕ} (x : Fin K → ℝ)
    (part : Fin K → Fin b) (rep : Fin b → Fin K) (p : ℝ[X]) :
    (ℝ × (Fin a → collisionSpace s x part)) →ₗ[ℝ] (Fin b → ℝ) where
  toFun v i := v.1 + ∑ j : Fin a, (p.eval (x (rep i))) ^ (j : ℕ) *
    (v.2 j : ℝ[X]).eval (x (rep i))
  map_add' v w := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext i
    simp [eval_smul, smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm]

/-- Lemma 2.1 for any partition of K distinct real sampling times. -/
theorem collision_dimension {K b s : ℕ} (x : Fin K → ℝ) (hx : Function.Injective x)
    (part : Fin K → Fin b) (hpart : Function.Surjective part) (hs : 0 < s) (hsK : s < K) :
    1 + Module.finrank ℝ (collisionSpace s x part) * ((K - 1) / s) ≤ b := by
  classical
  let V := collisionSpace s x part
  let : FiniteDimensional ℝ V := collisionSpace_finite x hx part hsK
  let a := (K - 1) / s
  let attainable := fun n : ℕ => ∃ p : ℝ[X], p ≠ 0 ∧ RespectsParts x part p ∧ p.natDegree = n
  let d := Nat.findGreatest attainable s
  have hd : attainable d := Nat.findGreatest_spec (Nat.zero_le s)
    ⟨1, one_ne_zero, by simp [RespectsParts], natDegree_one⟩
  obtain ⟨p, hp, hparts, hpd⟩ := hd
  have hds : d ≤ s := Nat.findGreatest_le _
  have hVd (f : V) : (f : ℝ[X]).natDegree ≤ d := by
    by_cases h : (f : ℝ[X]) = 0
    · simp [h]
    exact Nat.le_findGreatest f.property.1 ⟨f, h, f.property.2.2, rfl⟩
  obtain ⟨rep, hrep⟩ := hpart.hasRightInverse
  let T := blockEval (s := s) (a := a) x part rep p
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨c, f⟩ he
    let Q := C c + ∑ j : Fin a, p ^ (j : ℕ) * (f j : ℝ[X])
    have hQ : Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
      · intro i
        have heq := congrFun he (part i)
        change c + ∑ j : Fin a, (p.eval (x (rep (part i)))) ^ (j : ℕ) *
          (f j : ℝ[X]).eval (x (rep (part i))) = 0 at heq
        simpa [Q, eval_finsetSum, hparts _ i (hrep (part i)),
          fun j => (f j).property.2.2 _ i (hrep (part i))] using heq
      · have h1 := collision_blocks_degree_le p (le_of_eq hpd) c
            (fun j => (f j : ℝ[X])) (fun j => hVd (f j))
        have h2 : a * d ≤ K - 1 :=
          le_trans (Nat.mul_le_mul_left a hds) (Nat.div_mul_le_self (K - 1) s)
        simpa [Q] using lt_of_le_of_lt (h1.trans h2) (show K - 1 < K by omega)
    obtain ⟨hc, hf⟩ := collision_blocks_eq_zero p hp hpd c
      (fun j => (f j : ℝ[X])) (fun j => hVd (f j)) (fun j => (f j).property.2.1) hQ
    apply Prod.ext hc
    exact funext fun j => Subtype.ext (hf j)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank ℝ (ℝ × (Fin a → V)) ≤ Module.finrank ℝ (Fin b → ℝ) at hle
  simpa [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
    a, V, Nat.mul_comm] using hle

end Erdos190Lower
