import Erdos190Lower

open Erdos190Lower Filter Real

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    (log (k : ℝ))^2 / (16 * log 2) - C * log k * log (log k) ≤
      log (log ((H k : ℕ) : ℝ)) :=
  canonical_lower_bound

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    (log (k : ℝ))^2 / (16 * log 2) - C * log k * log (log k) ≤
      log (log ((W k ⌊sqrt (k : ℝ)⌋₊ : ℕ) : ℝ)) :=
  multicolor_lower_bound

example (t : ℕ) (_ht : 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 2*4^t ≤ r →
      c*(k:ℝ)^(1+(t:ℝ)/2)/(log (k:ℝ))^(6*t) ≤ log (W k r : ℝ) :=
  fixed_palette_lower_bound t

example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    c*(k:ℝ)^(3/2:ℝ)/(log (k:ℝ))^6 ≤ log (W k 8 : ℝ) :=
  eight_color_lower_bound

#print axioms Erdos190Lower.exists_canonical
#print axioms Erdos190Lower.eventually_representative_step
#print axioms Erdos190Lower.canonical_lower_bound
#print axioms Erdos190Lower.multicolor_lower_bound

#print axioms Erdos190Lower.fixed_palette_lower_bound
#print axioms Erdos190Lower.eight_color_lower_bound
#print axioms Erdos190Lower.dyadic_palette_bound
