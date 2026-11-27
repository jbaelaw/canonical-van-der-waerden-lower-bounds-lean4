import Erdos190Lower.BaseColoring
import Erdos190Lower.BoxWords
import Erdos190Lower.Canonical
import Erdos190Lower.ScheduleBound
import Erdos190Lower.ShiftedLift

namespace Erdos190Lower
open Real Filter

/-- Lemma 3.1 on the dyadic degrees needed by the proof. -/
def RepresentativeStep (k : ℕ) : Prop :=
  ∀ j < dyadicSteps (log k), ∀ q : ℕ, q.Prime → k < q →
  let D := dyadicDimension (log k) j
  log (log ((q:ℝ)^D)) ≤ (log k)^2 →
  ∃ b₁ b₂ : Fin (q^D) → Bool, HasShiftedRepresentatives (k:=k) (s:=2^j)
    (l:=(returnCutoff k (2^j)).factorial) (1/(2*(q:ℝ)^D)) b₁ b₂

private theorem stage_sizes {k j : ℕ} (hL : 1600 ≤ log (k:ℝ)) (hj : j ≤ dyadicSteps (log k)) :
    2^j < k ∧ returnCutoff k (2^j) ≤ k := by
  have hs := dyadic_terminal_degree_size hL
  let s := 2^j
  let S := 2^dyadicSteps (log k)
  change 8*(S:ℝ)*(S+1) ≤ sqrt k at hs
  have hsj : s ≤ S := Nat.pow_le_pow_right (by decide) hj
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hS : (1:ℝ) ≤ S := by exact_mod_cast hs1.trans hsj
  have hsj' : (s:ℝ) ≤ S := by exact_mod_cast hsj
  have hsmall : (s:ℝ)+1 ≤ sqrt k := by nlinarith [mul_nonneg (sub_nonneg.mpr hS) (show 0 ≤ (S:ℝ)+1 by positivity)]
  have hsqrt : 1 ≤ sqrt (k:ℝ) := by linarith [show (0:ℝ) ≤ s by positivity]
  have hle : sqrt k ≤ (k:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg (k:ℝ))]
  constructor
  · change s < k; exact_mod_cast (show (s:ℝ) < k by linarith)
  · apply Nat.ceil_le.mpr
    push_cast
    simpa [s] using (mul_le_mul_of_nonneg_right hsmall (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg k))

/-- The actual coloring witnessing the estimate, with its exact palette size. -/
theorem exists_avoiding_length_of_step {k : ℕ} (hL : 1600 ≤ log (k:ℝ)) (hrep : RepresentativeStep k) :
    ∃ N : ℕ, 1 < N ∧
      (log (k:ℝ))^2/(16*log 2) - 40*log k*log (log k) ≤ log (log (N:ℝ)) ∧
      ∃ c : Fin N → Fin (2 * 4^dyadicSteps (log k)), Avoids k 1 N c := by
  let t := dyadicSteps (log k)
  let B := ⌊exp (sqrt k)⌋₊
  let D := dyadicDimension (log k)
  obtain ⟨a,hlo,hhi⟩ := exists_paper_schedule hL
  let P (j : ℕ) := ∃ c : Fin (a.length j) → Fin (2 * 4^(t-j)), Avoids k (2^j) (a.length j) c
  have terminal : P t := by
    change ∃ c : Fin (a.length t) → Fin (2 * 4^(t-t)), Avoids k (2^t) (a.length t) c
    rw [Nat.sub_self,pow_zero,mul_one,a.terminal]
    exact terminal_two_color_avoids (by positivity) (dyadic_terminal_degree_size hL)
  have step (j : ℕ) (hj : j < t) (ih : P (j+1)) : P j := by
    obtain ⟨c,hc⟩ := ih
    obtain ⟨hprime,hq,hlen,hD,_,_⟩ := a.step j hj
    have hh := hhi j hj.le
    rw [hlen,Nat.cast_pow] at hh
    obtain ⟨b₁,b₂,hb⟩ := hrep j hj (a.prime j) hprime hq hh
    obtain ⟨hs,hH⟩ := stage_sizes hL hj.le
    obtain ⟨cc,hcc⟩ := degreeLift_factorial hs hprime (hH.trans_lt hq) hD b₁ b₂ hb c
      (by simpa only [pow_succ,Nat.mul_comm 2] using hc)
    have hcol : 4*(2*4^(t-(j+1))) = 2*4^(t-j) := by
      rw [show t-j = (t-(j+1))+1 by omega,pow_succ]; ring
    dsimp [P]; rw [hlen,←hcol]
    exact ⟨cc,hcc⟩
  have all (n : ℕ) (hn : n ≤ t) : P (t-n) := by
    induction n with
    | zero => simpa using terminal
    | succ n ih =>
      apply step _ (by omega)
      rw [show t-(n+1)+1 = t-n by omega]
      exact ih (by omega)
  obtain ⟨c,hc⟩ := (show P 0 by simpa using all t le_rfl)
  simp only [Nat.sub_zero, pow_zero] at c hc
  have hk : 0 < k := by
    by_contra! h
    obtain rfl : k=0 := by omega
    norm_num at hL
  have hB := dyadic_terminal_length_ge hL
  have hB₂ : 1 < B := by
    have : (16*1)^3 ≤ (16*k)^3 := by gcongr; omega
    change (16*k)^3 ≤ B at hB; omega
  have hM := hB₂.trans_le (a.lower 0 (Nat.zero_le _))
  exact ⟨_,hM,hlo,c,hc⟩

/-- Reduction of the printed theorem to the representative lemma at the prescribed parameters. -/
theorem lowerBound_of_representative_steps (hrep : ∀ᶠ k : ℕ in atTop, RepresentativeStep k) :
    PublishedLowerBound := by
  refine ⟨40,by norm_num,?_⟩
  filter_upwards [eventually_large_log,hrep] with k hL hrep
  obtain ⟨N,hN,hlo,c,hc⟩ := exists_avoiding_length_of_step hL hrep
  have hlt := length_lt_H_of_avoids (dyadic_palette_lt hL) c hc
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  exact hlo.trans (log_le_log (log_pos hN') (log_le_log (by linarith) (by exact_mod_cast hlt.le)))

end Erdos190Lower
