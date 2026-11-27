import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Erdos190Lower

/-- The prime for one degree-doubling step can be chosen above k with room for the
squared-digit map and with a gain of at least D/3 in log length. -/
theorem exists_length_prime {k D N : ℕ} (hD : 3 ≤ D) (hDk : D ≤ k)
    (hN : (16*k)^3 ≤ N) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ D*q^2 < N ∧ N < q^3 ∧ q ≤ N := by
  let v := (N/(16*D)).sqrt
  have hd : 0 < 16*D := by omega
  have hv : 16*k ≤ v := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le hd).mpr
    calc
      (16*k)^2*(16*D) ≤ (16*k)^2*(16*k) := by gcongr
      _ = (16*k)^3 := by ring
      _ ≤ N := hN
  obtain ⟨q,hq,hvq,hqu⟩ := Nat.exists_prime_lt_and_le_two_mul v (by omega)
  have hvsq : v^2*(16*D) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have hvsqu : N < (v+1)^2*(16*D) :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hvpos : 0 < v := by omega
  have hDp : 0 < D := by omega
  have hsmall : D*q^2 < N := by
    calc
      D*q^2 ≤ D*(2*v)^2 := by gcongr
      _ < v^2*(16*D) := by
        nlinarith [mul_pos hDp (pow_pos hvpos 2)]
      _ ≤ N := hvsq
  have hlarge : N < q^3 := by
    apply hvsqu.trans_le
    calc
      (v+1)^2*(16*D) ≤ q^2*q := by gcongr <;> omega
      _ = q^3 := by ring
  refine ⟨q,hq,by omega,hsmall,hlarge,?_⟩
  calc
    q = 1*q^1 := by simp
    _ ≤ D*q^2 := by gcongr <;> omega
    _ ≤ N := hsmall.le

/-- Successive interval lengths realized by primes, indexed from the outermost coloring. -/
structure LengthSchedule (k t B : ℕ) (D : ℕ → ℕ) where
  length : ℕ → ℕ
  prime : ℕ → ℕ
  terminal : length t = B
  lower : ∀ j ≤ t, B ≤ length j
  step : ∀ j < t, (prime j).Prime ∧ k < prime j ∧
    length j = prime j ^ D j ∧ D j * prime j ^ 2 < length (j+1) ∧
    length (j+1) < prime j ^ 3 ∧ prime j ≤ length (j+1)

theorem exists_length_schedule {k B : ℕ} (hB : (16*k)^3 ≤ B)
    (t : ℕ) (D : ℕ → ℕ) (hd : ∀ j < t, 3 ≤ D j ∧ D j ≤ k) :
    Nonempty (LengthSchedule k t B D) := by
  induction t generalizing D with
  | zero => exact ⟨⟨fun _ => B, fun _ => 2, rfl, fun _ _ => le_rfl, by simp⟩⟩
  | succ t ih =>
    obtain ⟨tail⟩ := ih (fun j => D (j+1)) (fun j hj => hd (j+1) (by omega))
    have hd0 := hd 0 (by omega)
    obtain ⟨q,hq,hk,hs,hl,hu⟩ :=
      exists_length_prime hd0.1 hd0.2 (hB.trans (tail.lower 0 (by omega)))
    refine ⟨{ length := fun | 0 => q^(D 0) | j+1 => tail.length j
              prime := fun | 0 => q | j+1 => tail.prime j
              terminal := tail.terminal
              lower := ?_
              step := ?_ }⟩
    · intro j hj
      cases j with
      | zero =>
        exact (tail.lower 0 (by omega)).trans (hl.le.trans (Nat.pow_le_pow_right hq.pos hd0.1))
      | succ j => exact tail.lower j (by omega)
    · intro j hj
      cases j with
      | zero => exact ⟨hq,hk,rfl,hs,hl,hu⟩
      | succ j => exact tail.step j (by omega)

theorem LengthSchedule.log_step {k t B : ℕ} {D : ℕ → ℕ}
    (a : LengthSchedule k t B D) (hB : 0 < B) {j : ℕ} (hj : j < t) :
    (D j : ℝ)/3 * Real.log (a.length (j+1)) ≤ Real.log (a.length j) ∧
    Real.log (a.length j) ≤ D j * Real.log (a.length (j+1)) := by
  obtain ⟨hq,_,heq,_,hl,hu⟩ := a.step j hj
  have hN := hB.trans_le (a.lower (j+1) (by omega))
  have hp : (0:ℝ) < a.prime j := by exact_mod_cast hq.pos
  have hn : (0:ℝ) < a.length (j+1) := by exact_mod_cast hN
  have hh := Real.log_le_log hn (by exact_mod_cast hl.le :
      (a.length (j+1) : ℝ) ≤ (a.prime j : ℝ)^3)
  rw [Real.log_pow] at hh
  have hr := Real.log_le_log hp (by exact_mod_cast hu :
      (a.prime j : ℝ) ≤ (a.length (j+1) : ℝ))
  rw [heq, Nat.cast_pow, Real.log_pow]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (D j))
    push_cast at hm
    linarith
  · exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)


/-- The prescribed terminal length contributes at most half the logarithm of k. -/
theorem terminal_loglog_upper {k : ℕ}
    (hB : 1 < ⌊Real.exp (Real.sqrt k)⌋₊) :
    Real.log (Real.log (⌊Real.exp (Real.sqrt k)⌋₊ : ℕ)) ≤ Real.log k / 2 := by
  have hf := Nat.floor_le (Real.exp_pos (Real.sqrt k)).le
  have hpos : (1 : ℝ) < (⌊Real.exp (Real.sqrt k)⌋₊ : ℕ) := by exact_mod_cast hB
  have hnext := Real.log_le_log (by linarith) hf
  rw [Real.log_exp] at hnext
  rw [← Real.log_sqrt (Nat.cast_nonneg k)]
  exact Real.log_le_log (Real.log_pos hpos) hnext

/-- The upper bounds on all dimension parameters give a uniform log-log cap
for each length constructed backwards from the specified terminal value. -/
theorem LengthSchedule.loglog_upper {k t B : ℕ} {D : ℕ → ℕ}
    (a : LengthSchedule k t B D) (hB : 1 < B) {L : ℝ} (hL : 1 ≤ L)
    (hterm : Real.log (Real.log B) ≤ L/2) (ht : (t : ℝ) ≤ L)
    (hd : ∀ i < t, (D i : ℝ) ≤ Real.exp (L/2)) {j : ℕ} (hj : j ≤ t) :
    Real.log (Real.log (a.length j)) ≤ L^2 := by
  have hpos : ∀ i ≤ t, (0 : ℝ) < Real.log (a.length i) := by
    intro i hi
    apply Real.log_pos
    exact_mod_cast hB.trans_le (a.lower i hi)
  have hmain : ∀ i ≤ t, Real.log (Real.log (a.length i)) ≤
      Real.log (Real.log B) + (t-i : ℕ) * (L/2) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => simp [a.terminal]
    | of_succ i hi ih =>
      have hs := (a.log_step (by omega) hi).2
      have hn := hpos (i+1) (by omega)
      have hmul := hs.trans (mul_le_mul_of_nonneg_right (hd i hi) hn.le)
      have hlog := Real.log_le_log (hpos i hi.le) hmul
      rw [Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp] at hlog
      have hcast : ((t-i : ℕ) : ℝ) = ((t-(i+1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show t-i = t-(i+1)+1 by omega)
      rw [hcast]
      linarith
  have hb : (↑(t-j) : ℝ) ≤ L := (by exact_mod_cast Nat.sub_le t j : (↑(t-j) : ℝ) ≤ t).trans ht
  have hh := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ L/2)
  nlinarith [hmain j hj, mul_nonneg (by linarith : 0 ≤ L) (sub_nonneg.mpr hL)]

end Erdos190Lower
