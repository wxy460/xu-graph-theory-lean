import XuGraph.Chapter03.GrinbergRims
import XuGraph.Chapter03.FaceSigns

namespace Xu.Grid
open Finset
set_option maxHeartbeats 1000000

theorem grinbergLengths : ∀ i, (grinbergRims i).route.length =
    if i < 21 then 5 else if i < 24 then 8 else 9 := by decide +kernel

theorem grinberg_congruence (σ : Fin 25 → ℤ)
    (w : ∑ i, (((grinbergRims i).route.length : ℤ) - 2) * σ i = 0) :
    3 ∣ 7 * σ 24 := by
  let f (i : Fin 25) := (((grinbergRims i).route.length : ℤ) - 2) * σ i
  have d : 3 ∣ ∑ i ∈ univ.erase 24, f i := by
    apply dvd_sum
    intro i m
    apply dvd_mul_of_dvd_left
    rw [grinbergLengths]
    have l : i < 24 := by have := (mem_erase.mp m).1;omega
    split_ifs <;> norm_num
  have z : (∑ i ∈ univ.erase 24, f i) + f 24 = 0 := by
    rw [sum_erase_add _ _ (mem_univ _)]
    exact w
  have e : f 24 = 7 * σ 24 := by
    unfold f
    exact congrArg (· * σ 24) (show ((grinbergRims 24).route.length : ℤ) - 2 = 7 from by decide +kernel)
  rw [e] at z
  omega

theorem grinberg_nonhamiltonian : (graph grinbergE).NonHamiltonian := by
  intro ham
  let R := drawing grinbergOK
  obtain ⟨g,_,d⟩ := grinbergFaces R (UGraph.hamilton_connected _ ham)
  obtain ⟨C,h⟩ := UGraph.hamilton_edges_iff.mp ham
  obtain ⟨σ,a,_,_,w⟩ := R.signs h g 24
  simp only [d] at w
  have b := grinberg_congruence σ w
  rw [a] at b
  norm_num at b

end Xu.Grid
