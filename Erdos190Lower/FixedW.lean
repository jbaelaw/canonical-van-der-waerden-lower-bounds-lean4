import Erdos190Lower.FixedColors
import Erdos190Lower.Theorem

namespace Erdos190Lower
open Filter Real

/-- For any fixed number of degree-doubling steps the coloring has a fixed palette.
The lower bound is uniform in the number of available colors above that palette. -/
theorem fixed_palette_lower_bound (t : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 2*4^t ≤ r →
      c*(k:ℝ)^(1+(t:ℝ)/2)/(log (k:ℝ))^(6*t) ≤ log (W k r : ℝ) := by
  obtain ⟨b,hb,hlinear⟩ := fixedBase_log_linear (2^t)
  refine ⟨fixedRateConstant t b, fixedRateConstant_pos t hb, ?_⟩
  filter_upwards [eventually_fixed_schedule_of_representative_steps t eventually_representative_step,
    eventually_fixed_admissible t, eventually_large_log, hlinear, fixedBase_ge (2^t),
    eventually_ge_atTop 1] with k hcol had hL hlin hlarge hk
  obtain ⟨a,col,hcol⟩ := hcol
  have hB : 1 < fixedBase k (2^t) := by
    have h16 : (16*1)^3 ≤ (16*k)^3 := by gcongr
    omega
  intro r hr
  have hR : 0 < r := lt_of_lt_of_le (by positivity : 0 < 2*4^t) hr
  have hlt := length_lt_W_of_avoids hr hR col hcol
  have mpos : 0 < (a.length 0 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0<fixedBase k (2^t)) (a.lower 0 (Nat.zero_le _)))
  exact (fixed_length_rate a hL had.1 hB hb hlin).trans
    (Real.log_le_log mpos (by exact_mod_cast hlt.le))

/-- A fixed eight-color instance. -/
theorem eight_color_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * (k:ℝ)^(3/2:ℝ) / (log (k:ℝ))^6 ≤ log (W k 8 : ℝ) := by
  obtain ⟨c,hc,h⟩ := fixed_palette_lower_bound 1
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with k hk
  have h₈ := hk 8 (by decide)
  norm_num at h₈ ⊢
  exact h₈

end Erdos190Lower
