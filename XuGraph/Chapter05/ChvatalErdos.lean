import XuGraph.Chapter05.OutsideRound
import XuGraph.Chapter01.HamiltonParts

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {A : Finset V} {H : Set V} {x y a b : V} [Fintype V]

theorem connectivity_le_neighbors (h : H.Nonempty) (i : y ∉ H) (j : y ∉ G.neighbors H) :
    G.vertexConnectivity ≤ (G.neighbors H).ncard := by
  let B := (H ∪ G.neighbors H)ᶜ
  have r : B.Nonempty := ⟨y,fun t => t.elim i j⟩
  have g : Chain.Gap G.step H.toFinset B.toFinset := by
    refine ⟨toFinset_nonempty.mpr h,toFinset_nonempty.mpr r,Finset.disjoint_left.mpr ?_,?_⟩
    · exact fun _ t w => (mem_toFinset.mp w) (.inl (mem_toFinset.mp t))
    intro u t v w l
    have k : v ∈ B := mem_toFinset.mp w
    exact k (.inr ⟨fun z => k (.inl z),u,mem_toFinset.mp t,l⟩)
  have d : Disjoint H (G.neighbors H) := disjoint_left.mpr fun _ u v => v.1 u
  have t := g.bound
  rw [← ncard_coe_finset,← ncard_coe_finset B.toFinset,coe_toFinset,coe_toFinset,
    show B = (H ∪ G.neighbors H)ᶜ from rfl,ncard_compl,ncard_union_eq d,Nat.card_eq_fintype_card] at t
  unfold vertexConnectivity
  omega

theorem PartAfter.separates (h : G.PartAfter A H) (r : G.LongestRound A) (i : A.Nonempty) :
    G.vertexConnectivity ≤ (G.neighbors H).ncard := by
  obtain ⟨x,p,n,e⟩ := r.1
  obtain ⟨a,t⟩ := i
  by_cases j : a ∈ G.neighbors H
  · obtain ⟨b,d⟩ := p.follows_cycle (a := a) (List.mem_toFinset.mp (e.symm ▸ t))
    have k : b ∈ G.afterNeighbors H p := ⟨a,j,d⟩
    exact connectivity_le_neighbors h.ne (fun z => h.outside _ z (afterNeighbors_sub e k))
      (h.after_miss r n e k)
  exact connectivity_le_neighbors h.ne (fun z => h.outside _ z t) j

theorem PartAfter.alpha_lower (h : G.PartAfter A H) (r : G.LongestRound A)
    (l : G.Loopless) (i : A.Nonempty) : G.vertexConnectivity < G.independenceNumber := by
  obtain ⟨x,p,n,e⟩ := r.1
  obtain ⟨a,t⟩ := h.ne
  have u := (h.after_insert r l n e t).bound
  have w : a ∉ G.afterNeighbors H p := fun k => h.outside _ t (afterNeighbors_sub e k)
  rw [ncard_insert_of_notMem w] at u
  exact Nat.lt_of_succ_le ((Nat.succ_le_succ ((h.separates r i).trans (h.after_count n e))).trans u)

theorem longest_round_exists (h : G.KConnected 2) :
    ∃ A, G.LongestRound A ∧ 3 ≤ A.card := by
  let pool := (Finset.univ : Finset V).powerset.filter (Chain.RoundOn G.step)
  have mem (A : Finset V) (t : Chain.RoundOn G.step A) : A ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),t⟩
  obtain ⟨B,r,c⟩ := G.round_start h (le_refl _)
  obtain ⟨A,j,m⟩ := Finset.exists_max_image pool Finset.card ⟨B,mem B r⟩
  exact ⟨A,⟨(Finset.mem_filter.mp j).2,fun T w => m T (mem T w)⟩,c.trans (m B (mem B r))⟩

theorem chvatal_erdos (s : G.Simple) (n : 3 ≤ G.order)
    (k : G.independenceNumber ≤ G.vertexConnectivity) : G.Hamiltonian := by
  by_cases m : G.independenceNumber = 1
  · exact G.complete_hamilton ((alpha_one s).mp m) n
  have w := independence_pos s.1
  obtain ⟨A,r,t⟩ := longest_round_exists (G := G) (show 2 ≤ G.vertexConnectivity by omega)
  obtain ⟨x,p,c,_,e⟩ := r.1.realize (ends := G.ends) (fun _ _ _ a => a) t
  refine ⟨x,p,c,fun v => List.mem_toFinset.mp (e.symm ▸ ?_)⟩
  by_contra d
  obtain ⟨H,h,_⟩ := G.has_part (S := A) d
  exact not_lt.mpr k (h.alpha_lower r s.1 (Finset.card_pos.mp (by omega)))

theorem ore_by_independence [Fintype E] [DecidableEq V]
    (s : G.Simple) (n : 3 ≤ G.order) (h : G.DegreeSum G.order) : G.Hamiltonian :=
  chvatal_erdos s n (alpha_bondy s (by omega) h)

end Xu.UGraph
