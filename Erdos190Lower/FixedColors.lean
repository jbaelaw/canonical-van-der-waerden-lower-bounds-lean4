import Erdos190Lower.MainReduction
import Erdos190Lower.FixedBase
import Erdos190Lower.FixedRate

/-! A fixed number of degree-doubling steps, starting at an exponential terminal length. -/
namespace Erdos190Lower
open Real Filter

/-- For a fixed step count, a terminal log-log of at most L still yields the
same L² cap needed by the lifting lemma. -/
private theorem fixed_loglog_cap {k t B : ℕ} {L : ℝ} (_hL : 0 ≤ L) (ht : (t:ℝ)+2 ≤ L)
    (a : LengthSchedule k t B (dyadicDimension L)) (hB : 1 < B)
    (hend : log (log (B:ℝ)) ≤ L) {j : ℕ} (hj : j ≤ t) :
    log (log (a.length j : ℝ)) ≤ L^2 := by
  have pos (i : ℕ) (hi : i ≤ t) : 0 < log (a.length i : ℝ) := by
    apply log_pos
    exact_mod_cast hB.trans_le (a.lower i hi)
  have bounds (i : ℕ) (hi : i ≤ t) :
      log (log (a.length i : ℝ)) ≤ L + (t-i:ℕ)*(L/2) := by
    induction hi using Nat.decreasingInduction with
    | self => simpa [a.terminal] using hend
    | of_succ i hi ih =>
      have upper := (a.log_step (by omega) hi).2
      have hd := dyadicDimension_le i (by linarith [Nat.cast_nonneg (α:=ℝ) t] : 1 ≤ L)
      have mul := upper.trans (mul_le_mul_of_nonneg_right hd (pos _ (by omega)).le)
      have bound := log_le_log (pos _ hi.le) mul
      rw [log_mul (exp_pos _).ne' (pos _ (by omega)).ne', log_exp] at bound
      have ri : ((t-i:ℕ):ℝ) = ((t-(i+1):ℕ):ℝ)+1 := by
        exact_mod_cast (show t-i = (t-(i+1))+1 by omega)
      rw [ri]; linarith
  have sub : ((t-j:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  have term := mul_le_mul_of_nonneg_right (sub.trans (by linarith : (t:ℝ) ≤ L-2))
    (show 0 ≤ L/2 by linarith)
  nlinarith [bounds _ hj]

private theorem fixed_stage_sizes {k s : ℕ} (h : (s+1)^2 ≤ k) :
    s < k ∧ returnCutoff k s ≤ k := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have h' : ((s:ℝ)+1)^2 ≤ k := by exact_mod_cast h
  have hl : (s:ℝ)+1 ≤ sqrt k := by nlinarith [sq_sqrt hk, sqrt_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) s]
  refine ⟨by nlinarith only [h, sq_nonneg (s:ℤ)], ?_⟩
  apply Nat.ceil_le.mpr
  push_cast
  exact (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _)).trans_eq (mul_self_sqrt hk)

/-- A concrete sequence of primes and the resulting coloring for a prescribed number of
iterations. The only combinatorial inputs are the terminal coloring and the two-bit lemma. -/
theorem fixed_schedule_of_step {k t B : ℕ} (hL : 1600 ≤ log (k:ℝ))
    (ht : t ≤ dyadicSteps (log (k:ℝ))) (htL : (t:ℝ)+2 ≤ log k)
    (hrep : RepresentativeStep k) (hB : (16*k)^3 ≤ B)
    (hterm : log (log B) ≤ log k) (hsk : (2^t+1)^2 ≤ k)
    (base : ∃ c : Fin B → Fin 2, Avoids k (2^t) B c) :
    ∃ a : LengthSchedule k t B (dyadicDimension (log k)),
      ∃ c : Fin (a.length 0) → Fin (2*4^t), Avoids k 1 (a.length 0) c := by
  let L := log (k:ℝ)
  let D := dyadicDimension L
  have hk : 0 < k := by nlinarith [Nat.one_le_two_pow (n:=t)]
  have hBpos : 1 < B := by
    have : (16*1)^3 ≤ (16*k)^3 := by gcongr; omega
    omega
  have hdim (j : ℕ) (hj : j < t) : 3 ≤ D j ∧ D j ≤ k := by
    have hc := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le.trans ht :
      (j:ℝ) ≤ dyadicSteps L) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
        (dyadicSteps_mul_log_two_le hL)
    constructor
    · exact (by decide : 3 ≤ 64).trans (dyadicDimension_ge (by dsimp [L]; linarith) hc)
    · have h := dyadicDimension_le j (by dsimp [L]; linarith : 1 ≤ L)
      dsimp only [L] at h
      rw [←log_sqrt (Nat.cast_nonneg k),exp_log (sqrt_pos.mpr (by positivity))] at h
      exact_mod_cast h.trans (sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hk)))
  obtain ⟨a⟩ := exists_length_schedule hB t D hdim
  let P j := ∃ c : Fin (a.length j) → Fin (2*4^(t-j)), Avoids k (2^j) (a.length j) c
  have all (j : ℕ) (hj : j ≤ t) : P j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      change ∃ c : Fin (a.length t) → Fin (2*4^(t-t)), Avoids k (2^t) (a.length t) c
      rw [a.terminal,Nat.sub_self,pow_zero,mul_one]
      exact base
    | of_succ j hj ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨qprime,kq,len,dq,_,_⟩ := a.step j hj
      have cap := fixed_loglog_cap (by dsimp [L]; linarith : 0 ≤ L) htL a hBpos hterm hj.le
      rw [len,Nat.cast_pow] at cap
      obtain ⟨b₁,b₂,hb⟩ := hrep j (hj.trans_le ht) (a.prime j) qprime kq cap
      have hpow := Nat.pow_le_pow_right (n:=2) (by decide) hj.le
      have hsz := fixed_stage_sizes (s:=2^j) (k:=k)
        (le_trans (by gcongr : (2^j+1)^2 ≤ (2^t+1)^2) hsk)
      obtain ⟨cc,hcc⟩ := degreeLift_factorial hsz.1 qprime (hsz.2.trans_lt kq) dq b₁ b₂ hb c
        (by simpa only [pow_succ,Nat.mul_comm 2] using hc)
      have col : 4*(2*4^(t-(j+1))) = 2*4^(t-j) := by
        rw [show t-j = (t-(j+1))+1 by omega,pow_succ]; ring
      dsimp only [P]; rw [len,←col]; exact ⟨cc,hcc⟩
  exact ⟨a, by simpa [P] using all 0 (Nat.zero_le _)⟩

/-- For every fixed number of lifts, the exponential terminal interval and all prime
stages can be realized simultaneously for all sufficiently large progression lengths. -/
theorem eventually_fixed_schedule_of_representative_steps (t : ℕ)
    (hrep : ∀ᶠ k : ℕ in atTop, RepresentativeStep k) : ∀ᶠ k : ℕ in atTop,
    ∃ a : LengthSchedule k t (fixedBase k (2^t)) (dyadicDimension (log (k:ℝ))),
      ∃ c : Fin (a.length 0) → Fin (2*4^t), Avoids k 1 (a.length 0) c := by
  filter_upwards [eventually_large_log, eventually_fixed_admissible t, hrep,
    fixedBase_ge (2^t), fixedBase_loglog_le (2^t), eventually_ge_atTop ((2^t+1)^2),
    fixedBase_two_color (2^t) Nat.one_le_two_pow] with k hL ht hrep hB he hsk hc
  exact fixed_schedule_of_step hL ht.1 ht.2 hrep hB he hsk hc

end Erdos190Lower
