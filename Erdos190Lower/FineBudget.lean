import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Erdos190Lower
namespace FineBudget

open Real

/-- Number of dyadic scales needed for the shifted grid of mesh `1/M`. -/
noncomputable def levels (M : ℕ) : ℕ := ⌈log (2 * (M:ℝ)) / log 2⌉₊

/-- Interval labels of the fine partition, including an allowance for both tails. -/
def bins (k s p : ℕ) : ℕ := 2 * (p+1) * (16*((s+1)*k^s)+2) + 4

/-- Upper bound on grid-boundary comparisons in one coordinate. -/
def planes (k s p : ℕ) : ℕ := k * (bins k s p + 1) * ((s+1)*k^s+2)

/-- Number of signs of all boundary comparisons in the full coefficient space. -/
def wordBound (k s p D : ℕ) : ℕ :=
  (D*(s+1)+1)^2 * (D * planes k s p+1)^(D*(s+1))

lemma mesh_le {M : ℕ} (hM : 0 < M) : 2 * (M:ℝ) ≤ (2:ℝ)^(levels M) := by
  have h := Nat.le_ceil (log (2 * (M:ℝ)) / log 2)
  have htwo : 0 < log 2 := Real.log_pos (by norm_num)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow]
  exact (div_le_iff₀ htwo).mp h

private lemma levels_log {M : ℕ} (hM : 2 ≤ M) :
    log ((levels M : ℝ)+1) ≤ 8 + log (log M) := by
  have mpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ht : (1/2:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hm2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ M by exact_mod_cast hM)
  have e : 0 ≤ log (2 * (M:ℝ)) / log 2 := by
    apply div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  have h := Nat.ceil_lt_add_one e
  change (levels M : ℝ) < _ at h
  rw [Real.log_mul (by norm_num) mpos.ne', add_div, div_self (by linarith)] at h
  have hdiv : log M / log 2 ≤ 2 * log M := by
    apply (div_le_iff₀ (by linarith : 0 < log 2)).mpr
    nlinarith [mul_nonneg (show 0 ≤ log (M:ℝ) by linarith) (show 0 ≤ log 2 - 1/2 by linarith)]
  have hb : (levels M:ℝ)+1 ≤ 8 * log M := by linarith
  have hx := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by norm_num) (by linarith)] at hx
  linarith [Real.log_le_self (show 0 ≤ (8:ℝ) by norm_num)]

private lemma planes_succ_le {k : ℕ} (hk : 1 ≤ k) (s p : ℕ) :
    planes k s p + 1 ≤ 256 * k * (p+1) * ((s+1)*k^s)^2 := by
  have hA : 1 ≤ (s+1)*k^s := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let A := (s+1)*k^s
  change 1 ≤ A at hA
  have hb : bins k s p+1 ≤ 48*(p+1)*A := by
    change 2*(p+1)*(16*A+2)+4+1 ≤ _
    have hh := Nat.mul_le_mul_left (2*(p+1)) (show 16*A+2 ≤ 18*A by omega)
    nlinarith [Nat.mul_le_mul_left (p+1) hA]
  have hu : planes k s p ≤ k * (48*(p+1)*A) * (3*A) := by
    unfold planes
    gcongr
    change A+2 ≤ 3*A
    omega
  have hp : 1 ≤ k * (p+1) * A^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  change _ ≤ 256 * k * (p+1) * A^2
  nlinarith

lemma log_planes {k s M : ℕ} (hk : 1 ≤ k) (hM : 2 ≤ M)
    (hL : 256 ≤ log (k:ℝ)) (hsize : log (log M) ≤ (log k)^2) :
    log ((planes k s (levels M):ℝ)+1) ≤ 8 * (s+1) * (log k)^2 := by
  let L := log (k:ℝ)
  have kl : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp := planes_succ_le hk s (levels M)
  have bound : ((planes k s (levels M):ℝ)+1) ≤
      256*(k:ℝ)*((levels M:ℝ)+1)*(((s:ℝ)+1)*(k:ℝ)^s)^2 := by exact_mod_cast hp
  have r := Real.log_le_log (by positivity) bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) kl.ne', Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at r
  have hscale := levels_log hM
  have hl256 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 256)
  have hslog := Real.log_le_self (show 0 ≤ (s:ℝ)+1 by positivity)
  change 256 ≤ L at hL
  change _ ≤ L^2 at hsize
  change _ ≤ 8 * ((s:ℝ)+1) * L^2
  dsimp only [L] at *
  have LL : L ≤ L^2 := by nlinarith
  have dnon : 0 ≤ (s:ℝ) := Nat.cast_nonneg s
  have h1 := mul_nonneg dnon (sub_nonneg.mpr LL)
  have h2 := mul_nonneg dnon (show 0 ≤ L-1 by linarith)
  dsimp only [L] at h1 h2 LL
  norm_num1 at r
  nlinarith [mul_self_nonneg (log (k:ℝ)-3), mul_nonneg dnon (sq_nonneg (log (k:ℝ)))]

/-- The fine words use only a fraction of the entropy of `k/s` independent bits. -/
theorem wordBound_log {k s M D : ℕ} (hk : 1 ≤ k) (hs : 0 < s) (hM : 2 ≤ M)
    (hL : 256 ≤ log (k:ℝ)) (hsize : log (log M) ≤ (log k)^2)
    (hsqrt : (s:ℝ) ≤ √(k:ℝ))
    (hD : (D:ℝ) ≤ √(k:ℝ) / (((s:ℝ)+1)^2 * (log k)^6)) :
    log 2 + log (wordBound k s (levels M) D : ℝ) < (k:ℝ) / s * log 2 := by
  let L := log (k:ℝ)
  let R := √(k:ℝ)
  let d := (s:ℝ)+1
  let U := (planes k s (levels M):ℝ)
  have hp := log_planes (s := s) hk hM hL hsize
  change log (U+1) ≤ 8*d*L^2 at hp
  change 256 ≤ L at hL
  change (D:ℝ) ≤ R / (d^2 * L^6) at hD
  have ld : 1 ≤ d := by dsimp [d]; linarith only [Nat.cast_nonneg (α := ℝ) s]
  have dp : 0 < d := by linarith
  have lpos : 0 < L := by linarith
  have u0 : 0 ≤ U := Nat.cast_nonneg _
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have rpos : 0 < R := Real.sqrt_pos.2 kpos
  have rsq : R^2 = k := Real.sq_sqrt kpos.le
  have rk : R ≤ k := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hk))
  have d0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have deq := (le_div_iff₀ (by positivity : 0 < d^2 * L^6)).mp hD
  have h1 : (1:ℝ) ≤ d^2 * L^6 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ld) (one_le_pow₀ (by linarith : 1 ≤ L))
  have dk : (D:ℝ) ≤ k := by linarith only [rk, deq, mul_nonneg d0 (sub_nonneg.mpr h1)]
  have logDu : log ((D:ℝ)*U+1) ≤ 10*d*L^2 := by
    have bl : (D:ℝ)*U+1 ≤ (2*(k:ℝ))*(U+1) := by
      have hkk : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hkk, mul_nonneg (sub_nonneg.mpr dk) u0, mul_nonneg kpos.le u0]
    have bo := Real.log_le_log (by positivity) bl
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) kpos.ne'] at bo
    change _ ≤ log 2 + L + log (U+1) at bo
    nlinarith only [bo, hp, hL, Real.log_two_lt_d9, mul_nonneg (sub_nonneg.mpr ld) (sq_nonneg L), sq_nonneg (L-2)]
  have wlog : log (wordBound k s (levels M) D : ℝ) =
      2 * log ((D:ℝ)*d+1) + ((D:ℝ)*d) * log ((D:ℝ)*U+1) := by
    simp only [wordBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    change log (((D:ℝ)*d+1)^2 * ((D:ℝ)*U+1)^(D*(s+1))) = _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    rfl
  have hlogd := Real.log_le_sub_one_of_pos (show 0 < (D:ℝ)*d+1 by positivity)
  have hlw : log (wordBound k s (levels M) D : ℝ) ≤ 12 * D * d^2 * L^2 := by
    rw [wlog]
    have ddl : 1 ≤ d*L^2 := one_le_mul_of_one_le_of_one_le ld (one_le_pow₀ (by linarith : 1 ≤ L))
    linarith only [hlogd, mul_nonneg (mul_nonneg d0 dp.le) (sub_nonneg.mpr ddl),
      mul_le_mul_of_nonneg_left logDu (mul_nonneg d0 dp.le)]
  have power : 48 * L^2 ≤ L^6 := by
    have q : 48 ≤ L^4 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 256) hL 4]
    linarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr q)]
  have hfrac : log (wordBound k s (levels M) D : ℝ) ≤ R/4 := by
    linarith only [hlw, deq, mul_le_mul_of_nonneg_left power (mul_nonneg d0 (sq_nonneg d))]
  have sz : (0:ℝ) < s := by exact_mod_cast hs
  have sr : R ≤ (k:ℝ)/s := by
    apply (le_div_iff₀ sz).mpr
    linarith only [rsq, mul_le_mul_of_nonneg_left hsqrt rpos.le]
  have rfour : 4 ≤ R := by
    have ll := Real.log_le_self kpos.le
    change L ≤ (k:ℝ) at ll
    exact Real.le_sqrt_of_sq_le (by linarith only [ll, hL])
  have ht : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hfrac, rfour, mul_lt_mul_of_pos_left ht rpos,
    mul_le_mul_of_nonneg_right sr (show 0 ≤ log 2 by linarith), Real.log_two_lt_d9]

/-- The strict integer inequality used directly in the two-color union bound. -/
theorem words_fit {k s M D : ℕ} (hk : 1 ≤ k) (hs : 0 < s) (hM : 2 ≤ M)
    (hL : 256 ≤ log (k:ℝ)) (hsize : log (log M) ≤ (log k)^2)
    (hsqrt : (s:ℝ) ≤ √(k:ℝ))
    (hD : (D:ℝ) ≤ √(k:ℝ) / (((s:ℝ)+1)^2 * (log k)^6)) :
    2 * wordBound k s (levels M) D < 2 ^ ⌈(k:ℝ)/s⌉₊ := by
  have hh := wordBound_log hk hs hM hL hsize hsqrt hD
  have hx : 0 < wordBound k s (levels M) D := by unfold wordBound; positivity
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil ((k:ℝ)/s)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hb := hh.trans_le hc
  rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by exact_mod_cast hx.ne')] at hb
  have h := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hb
  exact_mod_cast h

end FineBudget
end Erdos190Lower
