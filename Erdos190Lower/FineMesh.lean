import Erdos190Lower.Representatives
import Erdos190Lower.Digits

namespace Erdos190Lower

/-- An integer grid shifted by half a mesh never approaches either endpoint
more closely than half the mesh width. -/
theorem half_mesh_endpoint {M : ℕ} (hm : 0 < M) (a : ℕ) :
    1/(2*(M:ℝ)) ≤ endpointDistance (Int.fract ((a:ℝ)/M - 1/(2*(M:ℝ)))) := by
  let t : ℝ := (a:ℝ)/M - 1/(2*(M:ℝ))
  let z : ℤ := (a:ℤ) - (M:ℤ) * ⌊t⌋
  have hMr : (0:ℝ) < M := by exact_mod_cast hm
  have he : Int.fract t * (M:ℝ) = (z:ℝ) - 1/2 := by
    dsimp only [Int.fract, z]
    push_cast
    have h : t * (M:ℝ) = a - 1/2 := by dsimp [t]; field_simp
    linarith only [sub_mul t (⌊t⌋:ℝ) (M:ℝ), h, mul_comm (⌊t⌋:ℝ) (M:ℝ)]
  have hlo := mul_nonneg (Int.fract_nonneg t) hMr.le
  have hhi := mul_lt_mul_of_pos_right (Int.fract_lt_one t) hMr
  have hz0 : (0:ℝ) < (z:ℝ) := by linarith
  have hzM : (z:ℝ) < (M:ℝ)+1 := by linarith
  have hposZ : (0:ℤ) < z := by exact_mod_cast hz0
  have hltZ : z < (M:ℤ)+1 := by exact_mod_cast hzM
  have lo : (1:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
  have hi : (z:ℝ) ≤ (M:ℝ) := by exact_mod_cast (show z ≤ (M:ℤ) by omega)
  apply le_min
  · apply (div_le_iff₀ (by positivity)).mpr
    change 1 ≤ Int.fract t * (2 * (M:ℝ))
    linarith only [he,lo]
  · apply (div_le_iff₀ (by positivity)).mpr
    change 1 ≤ (1-Int.fract t) * (2*(M:ℝ))
    nlinarith only [he,hi]

/-- The grid condition for every shifted digit coordinate at the declared scale count. -/
theorem shiftedCoord_fine_mesh {q D i : ℕ} (hq : 0 < q) (hi : i ≤ D) (l n t : ℕ)
    (ht : 2*(q:ℝ)^D ≤ (2:ℝ)^t) :
    1 ≤ endpointDistance (shiftedCoord q l n i (1/(2*(q:ℝ)^D))) *
      (2:ℝ)^t := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hqD : (0:ℝ) < (q:ℝ)^D := pow_pos hqR _
  have hpow : (q:ℝ)^D = (q:ℝ)^i * (q:ℝ)^(D-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have he : ((l*n*q^(D-i):ℕ):ℝ)/(q:ℝ)^D = (l:ℝ)*n/(q:ℝ)^i := by
    push_cast; rw [hpow]
    field_simp
  have h := half_mesh_endpoint (M:=q^D) (pow_pos hq D) (l*n*q^(D-i))
  simp only [Nat.cast_pow] at h
  rw [he] at h
  change 1/(2*(q:ℝ)^D) ≤ endpointDistance (shiftedCoord q l n i _) at h
  have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < 2*(q:ℝ)^D)).mp h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ((by positivity : (0:ℝ) ≤ 1/(2*(q:ℝ)^D)).trans h))
  exact ht

end Erdos190Lower
