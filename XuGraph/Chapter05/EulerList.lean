import XuGraph.Chapter05.TourEuler

namespace Xu.Salesman

theorem euler_of_list {V E : Type*} {G : UGraph V E} {x : V} {T : Finset E}
    {M : List (V × V)} {p : (augment G T M).Walk x x}
    (a : p.edges.Nodup) (b : p.edges.length = T.card + M.length)
    (c : ∀ v, v ∈ p.vertices) : p.Euler := by
  classical
  have e : p.edges.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup a,b,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  exact ⟨a,fun i => List.mem_toFinset.mp (by rw [e];simp),c⟩

end Xu.Salesman
