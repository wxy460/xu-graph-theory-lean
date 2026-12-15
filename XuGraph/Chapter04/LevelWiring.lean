import XuGraph.Chapter04.MinimumRectangle
import XuGraph.Chapter04.LevelScaling

namespace Xu.Tiling
open Finset
noncomputable section
open LevelSearch
variable {E V : Type*} [Fintype E] {R : Squared E} {n m r : ℕ}

namespace Squared
namespace Wiring

variable (L : R.Wiring V) [LinearOrder V] (f : V ≃o Fin (n+1))

theorem profile (p : R.Perfect) (s : StrictMono L.y) (k : R.order = m)
    (b : r ≤ L.graph.outDegree L.source) (c : r ≤ L.graph.inDegree L.sink) :
    Profile (L.indexed f) m n r := by
  have j := (L.inj_index f p).injOn (s := ↑(Finset.univ : Finset E))
  obtain ⟨z,e⟩ := L.position_endpoints f s
  have eq (x y) : (f x).val = (f y).val ↔ x = y := Fin.val_inj.trans f.injective.eq_iff
  refine ⟨L.shape f p s k.le,?_,?_,?_⟩
  · rw [indexed,card_image_of_injOn j,card_univ];exact k
  · rw [← z,card_filter,indexed,sum_image j]
    simp only [index,eq]
    exact b
  have last (x) : (f x).val = n ↔ x = L.sink := by simpa only [e] using eq x L.sink
  rw [card_filter,indexed,sum_image j]
  simp only [index,last]
  exact c

theorem y_ordered (s : StrictMono L.y) :
    ∀ i < n, L.positions f i < L.positions f (i+1) := by
  intro i hi
  rw [positions,dif_pos hi.le,positions,dif_pos (show i+1 ≤ n from hi),s.lt_iff_lt,f.symm.lt_iff_lt]
  exact Nat.lt_succ_self i

theorem ends (s : StrictMono L.y) :
    L.positions f 0 = 0 ∧ L.positions f n = R.height := by
  obtain ⟨z,e⟩ := L.position_endpoints f s
  constructor
  · rw [← z,L.positions_label,L.y_source]
  simpa only [e] using (L.positions_label f L.sink).trans L.y_sink

theorem first_total (p : R.Perfect) (s : StrictMono L.y) :
    ∑ e ∈ L.indexed f, term (L.positions f) 0 e = R.width := by
  have z := (L.position_endpoints f s).1
  have eq (x y) : (f x).val = (f y).val ↔ x = y := Fin.val_inj.trans f.injective.eq_iff
  rw [← L.outflow,← z,indexed,sum_image (L.inj_index f p).injOn]
  simp only [term,L.gap_index]
  simp only [index,eq,DGraph.divergence]

theorem scaled_width {d : ℝ} {t : List Arc} {z : List ℤ} (p : R.Perfect)
    (s : StrictMono L.y) (nd : t.Nodup) (e : t.toFinset = L.indexed f)
    (u : ∀ i ≤ n, L.positions f i = d * LevelSearch.height z i) :
    R.width = d * (bands n t z).width := by
  have H := L.shape f p s (le_refl R.order)
  rw [← L.first_total f p s]
  change _ = d * ↑(t.map (balance z 0)).sum
  rw [← List.sum_toFinset _ nd,e,Int.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro w a
  obtain ⟨v,k⟩ := H.ordered w a
  rw [← balance_real,term,term,gap,gap,u _ k,u _ (v.le.trans k)]
  simp only [mul_sub,mul_ite,mul_zero]

end Wiring
end Squared
end

end Xu.Tiling
