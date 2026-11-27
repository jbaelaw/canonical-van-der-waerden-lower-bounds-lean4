import Erdos190Lower.BaseColoring
import Erdos190Lower.Iteration

namespace Erdos190Lower
open Real Filter

/-- Terminal size for a degree cutoff fixed independently of `k`. -/
def fixedBase (k s : ℕ) : ℕ := 2 ^ (k / (8*(s+1)^2))

private lemma log_fixedBase (k s : ℕ) :
    log (fixedBase k s : ℝ) = ((k/(8*(s+1)^2):ℕ):ℝ)*log 2 := by
  simp [fixedBase, Real.log_pow]

theorem fixedBase_two_color (s : ℕ) (hs : 1 ≤ s) : ∀ᶠ k : ℕ in atTop,
    ∃ c : Fin (fixedBase k s) → Fin 2, Avoids k s (fixedBase k s) c := by
  let A := 8*(s+1)^2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [eventually_ge_atTop A] with k hk
  let e := k/A
  have he : 1 ≤ e := (Nat.le_div_iff_mul_le hA).mpr (by simpa using hk)
  have ek : e*A ≤ k := Nat.div_mul_le_self k A
  have hk' : s < k := by dsimp [A] at hk; nlinarith
  apply exists_two_color_avoids (b:=e*(s+1)+2) hk'
  · rw [show e*(s+1)+2-1=e*(s+1)+1 by omega]
    apply Nat.lt_of_lt_of_le _ ek
    dsimp [A]
    have h1 := Nat.mul_le_mul_right s he
    nlinarith [Nat.zero_le (e*s^2)]
  · change (2^e)^(s+1)*2 < 2^(e*(s+1)+2)
    rw [← pow_mul,← pow_succ]; exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- The two-color terminal interval has exponentially many entries in `k`. -/
theorem fixedBase_log_linear (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*k ≤ log (fixedBase k s : ℝ) := by
  let A := 8*(s+1)^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hp : (0:ℝ) < A := by exact_mod_cast hA
  have h2 : 0 < log (2:ℝ) := by positivity
  refine ⟨log 2/(2*(A:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop A] with k hk
  have he : 1 ≤ k/A := (Nat.le_div_iff_mul_le hA).mpr (by simpa using hk)
  have hk' : k ≤ 2*((k/A)*A) := by
    have de := Nat.div_add_mod k A
    have hr := Nat.mod_lt k hA
    have gm := Nat.mul_le_mul_right A he
    nlinarith
  have hb : (k:ℝ) ≤ 2*((k/A:ℕ):ℝ)*A := by rw [mul_assoc]; exact_mod_cast hk'
  rw [log_fixedBase]; change _ ≤ ((k/A:ℕ):ℝ)*log 2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hb h2.le]

theorem fixedBase_loglog_le (s : ℕ) : ∀ᶠ k : ℕ in atTop,
    log (log (fixedBase k s : ℝ)) ≤ log (k:ℝ) := by
  let A := 8*(s+1)^2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [eventually_ge_atTop A] with k hk
  have he : 1 ≤ k/A := (Nat.le_div_iff_mul_le hA).mpr (by simpa using hk)
  have he' : (0:ℝ) < (k/A:ℕ) := by exact_mod_cast (show 0 < k/A by omega)
  have hle : ((k/A:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.div_le_self k A
  have h2 : log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [log_fixedBase]; change log (((k/A:ℕ):ℝ)*log 2) ≤ _
  exact Real.log_le_log (by positivity) ((mul_le_of_le_one_right he'.le h2).trans hle)

theorem fixedBase_ge (s : ℕ) : ∀ᶠ k : ℕ in atTop, (16*k)^3 ≤ fixedBase k s := by
  obtain ⟨c,hc,hl⟩ := fixedBase_log_linear s
  have ht : Tendsto (fun k : ℕ => sqrt (k:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1/c),hl,eventually_large_log] with k hx hl hk
  have h1 := (div_le_iff₀ hc).mp hx
  have hs : sqrt (k:ℝ) ≤ c*k := by
    have H := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (k:ℝ))
    nlinarith only [H, congrArg (fun z : ℝ => c*z) (Real.mul_self_sqrt (Nat.cast_nonneg k))]
  apply (dyadic_terminal_length_ge hk).trans
  apply Nat.floor_le_of_le
  calc exp (sqrt k) ≤ exp (log (fixedBase k s : ℝ)) := exp_le_exp.mpr (hs.trans hl)
       _ = _ := Real.exp_log (by dsimp [fixedBase]; positivity)

end Erdos190Lower
