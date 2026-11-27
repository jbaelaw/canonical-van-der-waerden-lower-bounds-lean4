import Erdos190Lower.BoxWords
import Erdos190Lower.Dimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace Erdos190Lower
open Real

/-- The number of coordinates, maximal short-return span, and first grid denominator. -/
noncomputable def eventDimension (k s : ℕ) : ℕ :=
  ⌊sqrt (k : ℝ) / (((s : ℝ)+1)^2 * (log k)^6)⌋₊
theorem eventDimension_dyadic {k : ℕ} (hk : 0 < k) (j : ℕ) :
    eventDimension k (2^j) = dyadicDimension (log k) j := by
  rw [dyadicDimension_log_eq (by exact_mod_cast hk)]
  simp [eventDimension]

/-- The admissible range implies the elementary square-root constraint used by both counts. -/
theorem admissible_square_bound {k s : ℕ} (hs : 1 ≤ s) (hL : 2 ≤ log (k : ℝ))
    (had : (s : ℝ) ≤ (k : ℝ)^(1/4 : ℝ) / (log k)^5) :
    ((s : ℝ)+1)^2 ≤ sqrt k := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hL' : 0 < log (k:ℝ) := by linarith
  have hpow : (2:ℝ) ≤ (log k)^5 := by calc
    _ ≤ (2:ℝ)^5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL _
  have hmul := (le_div_iff₀ (pow_pos hL' 5)).mp had
  have h' : (s:ℝ)+1 ≤ (k:ℝ)^(1/4:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (s:ℝ))]
  calc
    _ ≤ ((k:ℝ)^(1/4:ℝ))^2 := pow_le_pow_left₀ (by positivity) h' _
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]; norm_num

theorem eventDimension_mul_le (k s : ℕ) :
    (eventDimension k s : ℝ) * (((s : ℝ)+1)^2 * (log k)^6) ≤ sqrt k := by
  have hh := Nat.floor_le (show 0 ≤ sqrt k / (((s : ℝ)+1)^2 * (log k)^6) by positivity)
  change (⌊_⌋₊ : ℝ) * _ ≤ _
  by_cases hz : log (k : ℝ) = 0
  · simp [hz, Real.sqrt_nonneg]
  · exact (le_div_iff₀ (mul_pos (by positivity) (by positivity : 0 < (log k)^6))).mp hh

/-- A uniform logarithmic estimate for the factorial grid. -/
theorem log_gridWidth_le {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hS : ((s : ℝ)+1)^2 ≤ sqrt k) :
    log (gridWidth k s : ℝ) ≤ 16*((s : ℝ)+1)*sqrt k*log k := by
  let S := (s : ℝ)+1
  let X := sqrt (k : ℝ)
  let H := returnCutoff k s
  let L := log (k : ℝ)
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hS' : 2 ≤ S := by dsimp [S]; linarith
  have hX : 2*S ≤ X := by change 2*S ≤ sqrt k; change S^2 ≤ sqrt k at hS; nlinarith
  have hSlo : 0 < S := by linarith
  have hXlo : 1 ≤ X := by linarith
  have hXX : X^2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hSX : 1 ≤ S*X := one_le_mul_of_one_le_of_one_le (by linarith) hXlo
  have hHb : S*X ≤ (H:ℝ) := by simpa [S,X,H,returnCutoff] using (Nat.le_ceil (S*X))
  have hH : (H:ℝ) ≤ 2*S*X := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ S*X by positivity)
    have h : (H : ℝ) < S*X+1 := by simpa [H,returnCutoff,S,X] using h
    linarith
  have hHk : (H : ℝ) ≤ k := hH.trans (by nlinarith [mul_le_mul_of_nonneg_right hX (show 0 ≤ X by positivity)])
  have hHpos : (0:ℝ) < H := by linarith
  have hSk : S ≤ (k : ℝ) := by nlinarith
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have h2L : log 2 ≤ L := Real.log_le_log (by norm_num) h2
  have h64 : log 64 ≤ 6*L := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num; linarith
  have hfac : log (H.factorial : ℝ) ≤ (H : ℝ)*L := by
    have hpow : (H.factorial : ℝ) ≤ (H : ℝ)^H := by exact_mod_cast Nat.factorial_le_pow H
    have hpos : 0 < (H.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos H
    calc
      _ ≤ log ((H:ℝ)^H) := Real.log_le_log hpos hpow
      _ = _ := Real.log_pow _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hHpos hHk) (by positivity)
  have hSlog : log S ≤ L := Real.log_le_log hSlo hSk
  have hfacpos : (0:ℝ) < H.factorial := by exact_mod_cast Nat.factorial_pos H
  have heq : log (gridWidth k s : ℝ) = log 64 + log S + log (H.factorial : ℝ) + S*(log 2+L) := by
    unfold gridWidth
    push_cast
    change log (64*S*(H.factorial:ℝ)*((2:ℝ)*(k:ℝ))^(s+1)) = _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hSlo.ne', Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    simp [S,L]
  rw [heq]
  change _ ≤ 16*S*X*L
  nlinarith only [show 0 ≤ S*X*L by positivity, h64, hSlog, hfac, mul_le_mul_of_nonneg_right hH hL,
    mul_le_mul_of_nonneg_left h2L hSlo.le, mul_le_mul_of_nonneg_right hSX hL,
    mul_nonneg (show 0 ≤ S*L by positivity) (sub_nonneg.mpr hXlo)]

/-- Both terms of the global word count, measured against the effective support
scale `max 1 m * k/s`.  The loss `1 / (log k)^5` is uniform in `s` and `m`. -/
theorem global_word_log_budget {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hS : ((s : ℝ)+1)^2 ≤ sqrt k) {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) :
    ((eventDimension k s : ℝ)*m*log (gridWidth k s) +
      C*(eventDimension k s)*((s:ℝ)+1)^3*log k) * s * (log k)^5 ≤
    (16+C)*max 1 m*k := by
  let S := (s:ℝ)+1
  let X := sqrt (k:ℝ)
  let L := log (k:ℝ)
  let D : ℝ := eventDimension k s
  let F := (gridWidth k s : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hX : 0 ≤ X := sqrt_nonneg _
  have hXX : X^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsS : (s:ℝ) ≤ S := by dsimp [S]; linarith
  have hSX : S*s ≤ X := by change S^2 ≤ X at hS; nlinarith [mul_le_mul_of_nonneg_left hsS (show 0 ≤ S by dsimp [S]; positivity)]
  have hDb : D*(S^2*L^6) ≤ X := eventDimension_mul_le _ _
  have hFb : log F ≤ 16*S*X*L := log_gridWidth_le hk hs hS
  have hfirst : D*m*log F*s*L^5 ≤ 16*m*(k:ℝ) := by
    calc
      _ ≤ D*m*(16*S*X*L)*S*L^5 := by gcongr
      _ = (16*m*X)*(D*(S^2*L^6)) := by ring
      _ ≤ (16*m*X)*X := by gcongr
      _ = _ := by rw [← hXX]; ring
  have hsecond : C*D*S^3*L*s*L^5 ≤ C*k := by
    calc
      _ = C*(D*(S^2*L^6))*(S*s) := by ring
      _ ≤ C*X*X := by gcongr
      _ = _ := by rw [← hXX]; ring
  let B := max 1 m
  have hb1 : (1:ℝ) ≤ B := le_max_left _ _
  have hbm : m ≤ B := le_max_right _ _
  change (D*m*log F+C*D*S^3*L)*s*L^5 ≤ (16+C)*B*(k:ℝ)
  nlinarith only [hfirst,hsecond,mul_le_mul_of_nonneg_right hbm (show (0:ℝ) ≤ k by positivity),
    mul_le_mul_of_nonneg_right hb1 (show (0:ℝ) ≤ C*k by positivity)]

/-- For a return word the entire logarithmic count is at most
`C * sqrt k / (log k)^5`. Its support size is at least `sqrt k`. -/
theorem return_word_log_budget {k s h : ℕ} (hk : 2 ≤ k) (hh : returnCutoff k s < h)
    (hhk : h ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    C*((s:ℝ)+1)^2*eventDimension k s*log h*(log k)^5 ≤ C*sqrt k ∧
    s*sqrt k ≤ (h:ℝ) := by
  have hceil : ((s:ℝ)+1)*sqrt k ≤ (returnCutoff k s:ℝ) := by simp [returnCutoff, Nat.le_ceil]
  have hh' : (returnCutoff k s:ℝ) < h := by exact_mod_cast hh
  have hh0 : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hL : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hlog : log (h:ℝ) ≤ log (k:ℝ) := Real.log_le_log hh0 (by exact_mod_cast hhk)
  constructor
  · calc
      _ ≤ C*((s:ℝ)+1)^2*eventDimension k s*log k*(log k)^5 := by gcongr
      _ = C*((eventDimension k s:ℝ)*(((s:ℝ)+1)^2 * (log k)^6)) := by ring
      _ ≤ _ := by gcongr; exact eventDimension_mul_le k s
  · nlinarith only [hceil, hh', sqrt_nonneg (k:ℝ)]

/-- For each fixed absolute constant in the word count, the budget is available
simultaneously at every admissible degree once `k` is large. -/
theorem eventually_event_budget (C : ℝ) : ∀ᶠ k : ℕ in Filter.atTop,
    2 ≤ log (k:ℝ) ∧ 16*(16+C) ≤ log 2*(log k)^5 := by
  have ht : Filter.Tendsto (fun k : ℕ => log (k:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  filter_upwards [ht.eventually_ge_atTop (max 2 (16*(16+C)/log 2))] with k hk
  have hl : (2:ℝ) ≤ log k := (le_max_left _ _).trans hk
  have hb := (div_le_iff₀ h2).mp ((le_max_right _ _).trans hk)
  have hp : log (k:ℝ) ≤ (log k)^5 := by
    calc
      _ = (log k)^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact ⟨hl, by nlinarith only [hb, mul_le_mul_of_nonneg_left hp h2.le]⟩

private theorem sqrt_le_of_support {k s b : ℕ} (hs : 1 ≤ s) (hS : ((s:ℝ)+1)^2 ≤ sqrt k)
    (hcard : k ≤ b*s) : sqrt k ≤ (b:ℝ) := by
  have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hsX : (s:ℝ) ≤ sqrt k := by nlinarith only [hS, sq_nonneg (s:ℝ), hsr]
  have hprod : sqrt k *sqrt k ≤ (b:ℝ)*s := by rw [Real.mul_self_sqrt (by positivity)]; exact_mod_cast hcard
  by_contra! hlt
  nlinarith only [hprod,mul_lt_mul_of_pos_right hlt (show (0:ℝ)<s by linarith),
    mul_le_mul_of_nonneg_left hsX (sqrt_nonneg (k:ℝ))]

/-- The collision-dimension bound and the always-valid support bound combine
with the global count at the paper's LLL weights. -/
theorem global_support_budget {k s b m : ℕ} {C : ℝ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hsk : s < k) (hC : 0 ≤ C) (hL : 2 ≤ log (k:ℝ))
    (hbig : 16*(16+C) ≤ log 2*(log k)^5) (had : (s : ℝ) ≤ (k : ℝ)^(1/4 : ℝ) / (log k)^5)
    (hcard : k ≤ b*s) (hrank : 1 + m*((k-1)/s) ≤ b) :
    (eventDimension k s:ℝ)*m*log (gridWidth k s) + C*(eventDimension k s)*((s:ℝ)+1)^3*log k
      ≤ (log 2 / 8)*b ∧ sqrt k ≤ (b:ℝ) := by
  have hS := admissible_square_bound hs hL had
  refine ⟨?_, sqrt_le_of_support hs hS hcard⟩
  have hratio : max 1 (m:ℝ) * k ≤ 2*(b:ℝ)*s := by
    let a := (k-1)/s
    have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (show s ≤ k-1 by omega))
    have he := Nat.div_add_mod (k-1) s
    have hmod := Nat.mod_lt (k-1) (by omega : 0<s)
    change s*a+(k-1)%s = k-1 at he
    have hka : k ≤ 2*a*s := by
      have e := Nat.sub_add_cancel (show 1 ≤ k by omega)
      have f := Nat.mul_le_mul_right s ha
      nlinarith
    change 1 + m*a ≤ b at hrank
    by_cases hm : m = 0
    · simp [hm]; exact_mod_cast (show k ≤ 2*b*s by nlinarith)
    · have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      rw [max_eq_right hm']
      have e := Nat.mul_le_mul_left m hka
      have f := Nat.mul_le_mul_right (2*s) (show m*a ≤ b by omega)
      exact_mod_cast (show m*k ≤ 2*b*s by nlinarith)
  have hg := global_word_log_budget hk hs hS hC (show 0 ≤ (m:ℝ) by positivity)
  have hsp : 0 < (s:ℝ)*(log k)^5 := mul_pos (by exact_mod_cast (show 0<s by omega)) (pow_pos (by linarith) _)
  apply (le_of_mul_le_mul_right _ hsp)
  calc
    _ ≤ (16+C)*max 1 (m:ℝ)*k := by simpa [mul_assoc] using hg
    _ ≤ (16+C)*(2*(b:ℝ)*s) := by rw [mul_assoc]; gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hbig (show (0:ℝ) ≤ b*s by positivity)]

/-- For long returns the support lower bound alone pays for the local count. -/
theorem return_support_budget {k s h b : ℕ} {C : ℝ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hL : 2 ≤ log (k:ℝ)) (hbig : 16*(16+C) ≤ log 2*(log k)^5)
    (hh : returnCutoff k s < h) (hhk : h ≤ k) (hcard : h ≤ b*s) :
    C*((s:ℝ)+1)^2*eventDimension k s*log h ≤ (log 2 / 8)*b ∧ sqrt k ≤ (b:ℝ) := by
  obtain ⟨ha,hb⟩ := return_word_log_budget hk hh hhk hC
  have hspos : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have hX : sqrt k ≤ (b:ℝ) := by
    apply le_of_mul_le_mul_left _ hspos
    calc
      _ ≤ (h:ℝ) := hb
      _ ≤ (s:ℝ)*b := by rw [mul_comm]; exact_mod_cast hcard
  refine ⟨le_of_mul_le_mul_right ?_ (pow_pos (show 0 < log (k:ℝ) by linarith) 5), hX⟩
  calc
    _ ≤ C*sqrt k := ha
    _ ≤ C*b := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hbig (show (0:ℝ) ≤ b by positivity),
      show (0:ℝ) ≤ C*b by positivity, show (0:ℝ) ≤ b by positivity]

end Erdos190Lower
