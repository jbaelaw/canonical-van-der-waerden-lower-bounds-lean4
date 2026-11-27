import Erdos190Lower.CoarseExistence
import Erdos190Lower.FineColoring
import Erdos190Lower.Multicolor
import Erdos190Lower.TwoBits

namespace Erdos190Lower
open Real Filter

/-- Construction of both bits for the full range of the prime iteration. -/
theorem eventually_representative_step : ∀ᶠ k : ℕ in atTop, RepresentativeStep k := by
  filter_upwards [eventually_large_log, eventually_coarse_coloring] with k hL coarse
  intro j hj q hq hkq
  dsimp only
  intro cap
  obtain ⟨hk,_,hD⟩ := coarse_dyadic_sizes hL hj
  have hkpos : 0 < k := by omega
  let s : ℕ := 2^j
  let D := dyadicDimension (log k) j
  have dim : eventDimension k s = D := eventDimension_dyadic hkpos j
  have dpos : 1 ≤ D := dim ▸ hD
  have hpow : 2 ≤ q^D := by
    have hp := Nat.pow_le_pow_right hq.pos dpos
    simpa only [pow_one] using (hq.two_le.trans (by simpa using hp) : 2 ≤ q^D)
  have had : (s:ℝ) ≤ (k:ℝ)^(1/4:ℝ)/(log (k:ℝ))^5 := by simpa [s] using dyadic_degree_cap hL hj.le
  have hs : 1 ≤ s := Nat.one_le_two_pow
  have hs' : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have hsqrt : (s:ℝ) ≤ sqrt k := by
    have e := admissible_square_bound hs (by linarith) had
    nlinarith [sq_nonneg (s:ℝ)]
  have hdim : (D:ℝ) ≤ sqrt k / (((s:ℝ)+1)^2 * (log k)^6) := by
    rw [←dim]; exact Nat.floor_le (by positivity)
  obtain ⟨c,hc⟩ := coarse j hj (gridWidth_pos hkpos s)
  obtain ⟨b,hb⟩ := FineColoring.exists_fine_bit (q:=q) (D:=D) (returnCutoff k s).factorial hq.pos hs
    hkpos hpow (by linarith) (by simpa [D] using cap) hsqrt hdim
  exact ⟨firstBit hkpos c,b,representatives_of_two_bits hkpos c b hc hb⟩

/-- Theorem 1.1 of the November 26 preprint (DOI 10.5281/zenodo.24545436). -/
theorem canonical_lower_bound : PublishedLowerBound :=
  lowerBound_of_representative_steps eventually_representative_step

/-- Corollary for the ordinary multicolor number, using the same colorings. -/
theorem multicolor_lower_bound : MulticolorLowerBound :=
  multicolor_of_representative_steps eventually_representative_step

end Erdos190Lower
