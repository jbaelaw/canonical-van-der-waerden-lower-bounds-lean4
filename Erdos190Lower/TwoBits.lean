import Erdos190Lower.BitProperties
import Erdos190Lower.FirstRepresentative
import Erdos190Lower.MainReduction

namespace Erdos190Lower

/-- Pull the coarse box coloring back under the q-adic coordinate map. -/
noncomputable def firstBit {k s q D : ℕ} (hk : 0 < k)
    (bit : (Fin D → Fin (gridWidth k s)) → Bool) (n : Fin (q^D)) : Bool :=
  bit (fun i => ⟨boxIndex (gridWidth k s) ((n.val:ℝ)/(q:ℝ)^(i.val+1)),
    boxIndex_lt (gridWidth_pos hk s) _⟩)

/-- The two colorings of boxes together give the representative lemma for all
integer samples of every polynomial of degree at most s. -/
theorem representatives_of_two_bits {k s q D : ℕ} (hk : 0 < k)
    (bit : (Fin D → Fin (gridWidth k s)) → Bool)
    (b₂ : Fin (q^D) → Bool)
    (hc : ForcesShortReturns k s (gridWidth k s) D (returnCutoff k s) (gridWidth_pos hk s) bit)
    (hf : FineUnwraps (k:=k) (s:=s) (l:=(returnCutoff k s).factorial) (1/(2*(q:ℝ)^D)) b₂) :
    HasShiftedRepresentatives (k:=k) (s:=s) (l:=(returnCutoff k s).factorial)
      (1/(2*(q:ℝ)^D)) (firstBit hk bit) b₂ := by
  intro p x hp hps hx h₁ h₂ i
  let w := wordOf k (gridWidth k s) (gridWidth_pos hk s) (coarseOrbit (D:=D) p q)
  have hw : IsBoxWord s (gridWidth_pos hk s) w :=
    ⟨_,fun u => (coarseOrbit_natDegree_le ..).trans hps,rfl⟩
  have eqb (t : Fin k) : bit (w t) = firstBit hk bit (x t) := by
    congr 1; funext u; apply Fin.ext
    simp [w,wordOf,hx]
  obtain ⟨a,z,hspan,hr⟩ := hc w hw (fun t u => (eqb t).trans ((h₁ t u).trans (eqb u).symm))
  exact hf p x hp hps hx h₂ i (first_representative_of_window hk p x hps hx hr hspan _ i)

end Erdos190Lower
