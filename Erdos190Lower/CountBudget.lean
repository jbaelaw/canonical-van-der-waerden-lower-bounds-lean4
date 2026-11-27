import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos190Lower

private lemma product_envelope {k a b i j : ℕ} (ha : a ≤ k^i) (hb : b ≤ k^j) :
    a*b ≤ k^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

private lemma power_envelope {k a i n t : ℕ} (hk : 0 < k) (ha : a ≤ k^i) (hn : n≤t) :
    a^n ≤ k^(i*t) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left ha n).trans (Nat.pow_le_pow_right (pow_pos hk i) hn)

private lemma add_envelope {k a b i j : ℕ} (hk : 2 ≤ k) (ha : a ≤ k^i) (hb : b ≤ k^j) :
    a+b ≤ k^(i+j+1) := by
  have hp : 0 < k := by omega
  have hi := Nat.pow_le_pow_right hp (show i ≤ i+j by omega)
  have hj := Nat.pow_le_pow_right hp (show j ≤ i+j by omega)
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_left (k^(i+j)) hk, ha.trans hi, hb.trans hj]

/-- The cardinality of all integer codes and floor-word signatures, including the
common choices of rows and columns, has the uniform polynomial-in-`k` overhead
needed by the global incidence count. `F` occurs only through the free coordinates. -/
theorem global_count_envelope {k s r m D F H Z R : ℕ} (hk : 4≤k) (hs : s≤k)
    (hrm : r+m=s) (hd : 1≤D) (hH : H ≤ (k+1)^s) (hZ : Z ≤ (s+1)*H)
    (hR : R ≤ 1+s*H*(1+r*(r.factorial*H^r)*(2+m*H))) :
    k*(k^2)^r*s^s * (((Z+1)*(2*Z+1)^r*F^m)*((s+2)*(k*(2*R+1)+1)^(s+1)))^D ≤
      F^(m*D)*k^(200*(s+1)^3*D) := by
  have hk2 : 2 ≤ k := by omega
  have hp : 0 < k := by omega
  have hr : r ≤ s := by omega
  have hm : m ≤ s := by omega
  have one : 1 ≤ k^1 := by simp; omega
  have two : 2 ≤ k^1 := by simpa using hk2
  have sk : s ≤ k^1 := by simpa using hs
  have rk : r ≤ k^1 := by simpa using hr.trans hs
  have mk : m ≤ k^1 := by simpa using hm.trans hs
  have k1 : k ≤ k^1 := by simp
  have sk2 : s+2 ≤ k^2 := by nlinarith only [hk, hs, Nat.mul_le_mul_left k hk2]
  have k2 : k+1 ≤ k^2 := by nlinarith only [hk, hs, Nat.mul_le_mul_left k hk2]
  have H' := hH.trans (power_envelope hp k2 (le_refl s))
  have Z' := hZ.trans (product_envelope (by omega : s+1 ≤ k^2) H')
  have fac : r.factorial ≤ k^s := r.factorial_le_pow.trans <|
    (Nat.pow_le_pow_left (hr.trans hs) r).trans (Nat.pow_le_pow_right hp hr)
  have hbR : R ≤ k^(20*(s+1)^2) := by
    apply (hR.trans (add_envelope hk2 one (product_envelope (product_envelope sk H')
      (add_envelope hk2 one (product_envelope (product_envelope rk
        (product_envelope fac (power_envelope hp H' hr))) (add_envelope hk2 two
          (product_envelope mk H'))))))).trans
    apply Nat.pow_le_pow_right hp
    nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
  let enc := (Z+1)*(2*Z+1)^r
  let chart := (s+2)*(k*(2*R+1)+1)^(s+1)
  have enc' : enc ≤ k^(20*(s+1)^2) := by
    apply (product_envelope (add_envelope hk2 Z' one) (power_envelope hp
      (add_envelope hk2 (product_envelope two Z') one) hr)).trans
    apply Nat.pow_le_pow_right hp; nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
  have chart' : chart ≤ k^(45*(s+1)^3) := by
    apply (product_envelope sk2 (power_envelope hp (add_envelope hk2
      (product_envelope k1 (add_envelope hk2 (product_envelope two hbR) one)) one)
      (le_refl (s+1)))).trans
    apply Nat.pow_le_pow_right hp
    nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
  have each : enc*chart ≤ k^(65*(s+1)^3) := by
    apply (product_envelope enc' chart').trans
    apply Nat.pow_le_pow_right hp; nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
  have geo : k*(k^2)^r*s^s ≤ k^(1+3*s) := by
    apply (product_envelope (product_envelope k1 (power_envelope hp (le_refl (k^2)) hr))
      (power_envelope hp sk (le_refl s))).trans
    apply Nat.pow_le_pow_right hp; omega
  have hh := product_envelope geo (power_envelope hp each (le_refl D))
  have aux : 1+3*s ≤ 135*(s+1)^3*D := by
    calc _ ≤ 135*(s+1)^3 := by nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
         _ ≤ _ := by simpa only [mul_one] using Nat.mul_le_mul_left (135*(s+1)^3) hd
  have total : k*(k^2)^r*s^s*(enc*chart)^D ≤ k^(200*(s+1)^3*D) := by
    apply hh.trans; apply Nat.pow_le_pow_right hp; nlinarith only [aux]
  change k*(k^2)^r*s^s*((enc*F^m)*chart)^D ≤ _
  rw [show enc*F^m*chart = F^m*(enc*chart) by ring, mul_pow, ←pow_mul]
  calc _ = F^(m*D)*(k*(k^2)^r*s^s*(enc*chart)^D) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ total

/-- Real exponential bound in the normalization used by the per-class LLL budget. -/
theorem global_count_real {k s m D F n : ℕ} (hk : 0 < k) (hF : 0 < F)
    (hn : n ≤ F^(m*D)*k^(200*(s+1)^3*D)) :
    (n:ℝ) ≤ Real.exp ((D:ℝ)*m*Real.log F + 200*(D:ℝ)*(s+1)^3*Real.log k) := by
  calc (n:ℝ) ≤ (F:ℝ)^(m*D)*(k:ℝ)^(200*(s+1)^3*D) := by exact_mod_cast hn
       _ = _ := by
         rw [Real.exp_add]
         congr 1
         · rw [show (D:ℝ)*m*Real.log F = (((m*D:ℕ):ℝ))*Real.log F by push_cast; ring,
             Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hF)]
         · rw [show 200*(D:ℝ)*(s+1)^3*Real.log k = (((200*(s+1)^3*D:ℕ):ℝ))*Real.log k by
              push_cast; ring, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hk)]

end Erdos190Lower
