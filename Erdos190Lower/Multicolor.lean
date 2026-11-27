import Erdos190Lower.MainReduction

namespace Erdos190Lower
open Filter Real

/-- The usual r-color van der Waerden property, in the order (k; r). -/
def ForcesMono (N k r : ℕ) : Prop :=
  ∀ c : ℕ → Fin r, ∃ a d : ℕ, 0 < d ∧
    (∀ i : Fin k, a + i.val*d < N) ∧
    ∀ i j : Fin k, c (a+i.val*d) = c (a+j.val*d)

theorem exists_forcesMono (k r : ℕ) : ∃ N, ForcesMono N k r := by
  obtain ⟨T,hT⟩ := boundedGrid (κ := Fin r) (Finset.range k)
  refine ⟨T.sup id + 1, fun c => ?_⟩
  obtain ⟨d,hd,b,color,h⟩ := hT c
  have hc (i : Fin k) : b+i.val*d ∈ T ∧ c (b+i.val*d)=color := by
    simpa [nsmul_eq_mul,mul_comm,add_comm] using h i.val (Finset.mem_range.mpr i.isLt)
  exact ⟨b,d,hd,fun i => Nat.lt_succ_of_le (Finset.le_sup (f:=id) (hc i).1),
    fun i j => (hc i).2.trans (hc j).2.symm⟩

open Classical in
noncomputable def W (k r : ℕ) : ℕ := Nat.find (exists_forcesMono k r)

theorem length_lt_W_of_avoids {k N r R : ℕ} (hr : r ≤ R) (hR : 0 < R)
    (c : Fin N → Fin r) (hc : Avoids k 1 N c) : N < W k R := by
  classical
  by_contra! h
  let color : ℕ → Fin R := fun n => if hn : n<N then (c ⟨n,hn⟩).castLE hr else ⟨0,hR⟩
  have hw : ForcesMono (W k R) k R := Nat.find_spec (exists_forcesMono k R)
  obtain ⟨a,d,hd,hi,hm⟩ := hw color
  let x (i : Fin k) : Fin N := ⟨a+i.val*d,(hi i).trans_le h⟩
  have eqc (i : Fin k) : color (a+i.val*d) = (c (x i)).castLE hr := dif_pos ((hi i).trans_le h)
  let p : Polynomial ℝ := Polynomial.C (d:ℝ)*Polynomial.X + Polynomial.C (a:ℝ)
  have hn : p.natDegree = 1 := by
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold p; rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hd', Polynomial.natDegree_X]
  apply hc p x (by omega) (by omega)
  · intro i; simp [p,x]; ring
  · intro i j; apply Fin.ext
    have hh := hm i j; rw [eqc,eqc] at hh
    exact congrArg (fun v : Fin R => v.val) hh

/-- The unrounded palette estimate stated in the last paragraph of the proof. -/
theorem dyadic_palette_bound {k : ℕ} (hL : 1600 ≤ log (k:ℝ)) :
    2 * (4:ℝ)^dyadicSteps (log k) ≤ 2*sqrt (k:ℝ)/(log k)^10 := by
  have hk : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    norm_num at hL
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < log (k:ℝ) := by linarith
  have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,h4,log_sqrt hk'.le]
  nlinarith [dyadicSteps_mul_log_two_le hL]

theorem dyadic_palette_le_sqrt {k : ℕ} (hL : 1600 ≤ log (k:ℝ)) :
    2*4^dyadicSteps (log k) ≤ ⌊sqrt (k:ℝ)⌋₊ := by
  have hk : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    norm_num at hL
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := dyadicSteps_mul_log_two_le hL
  have hlogL : log 2 ≤ log (log k) := log_le_log (by norm_num) (by linarith)
  have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  apply Nat.le_floor
  push_cast
  apply (log_le_log_iff (by positivity) (sqrt_pos.mpr hk')).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,h4,log_sqrt hk'.le]
  nlinarith [log_pos (by norm_num : (1:ℝ)<2)]

/-- The same witnesses also bound the ordinary van der Waerden number at floor(sqrt k) colors. -/
def MulticolorLowerBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    let L := log (k:ℝ)
    L^2/(16*log 2) - C*L*log L ≤ log (log (W k ⌊sqrt (k:ℝ)⌋₊ : ℝ))

theorem multicolor_of_representative_steps (hrep : ∀ᶠ k : ℕ in atTop, RepresentativeStep k) :
    MulticolorLowerBound := by
  refine ⟨40,by norm_num,?_⟩
  filter_upwards [eventually_large_log,hrep] with k hL hrep
  obtain ⟨N,hN,hlo,c,hc⟩ := exists_avoiding_length_of_step hL hrep
  have hr := dyadic_palette_le_sqrt hL
  have hl := length_lt_W_of_avoids hr ((by positivity : 0<2*4^dyadicSteps (log k)).trans_le hr) c hc
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  exact hlo.trans (log_le_log (log_pos hN') (log_le_log (by linarith) (by exact_mod_cast hl.le)))

end Erdos190Lower
