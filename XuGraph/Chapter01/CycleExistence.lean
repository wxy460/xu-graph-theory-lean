import XuGraph.Chapter01.MinimumCycles
import XuGraph.Chapter01.Induced
import XuGraph.Chapter01.LineGraph

namespace Xu
open Finset SimpleGraph
variable {V E : Type*} [Fintype V] [DecidableEq V]

theorem dense_core (H : SimpleGraph V) [DecidableRel H.Adj] (v : Nonempty V)
    (many : Fintype.card V ≤ edgesOn H univ) :
    ∃ P : Finset V, P.Nonempty ∧ ∀ x ∈ P, 2 ≤ #(P.filter (H.Adj x)) := by
  let A := (univ : Finset (Finset V)).filter fun S => S.Nonempty ∧ #S ≤ edgesOn H S
  have ne : A.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,@univ_nonempty V _ v,by rwa [card_univ]⟩⟩
  obtain ⟨P,hP,minP⟩ := exists_min_image A card ne
  obtain ⟨pos,big⟩ := (mem_filter.mp hP).2
  refine ⟨P,pos,?_⟩
  intro x m
  have erase := add_vertex H (P.erase x) x (notMem_erase x P)
  rw [insert_erase m] at erase
  have pn : (P.erase x).Nonempty := by
    by_contra! empty
    rw [empty,sum_empty,add_zero] at erase
    have z := induced_count H ∅
    rw [sum_empty] at z
    have := card_pos.mpr pos
    omega
  have fewer : edgesOn H (P.erase x) < #(P.erase x) := by
    by_contra! d
    exact (card_erase_lt_of_mem m).not_ge (minP _ (mem_filter.mpr ⟨mem_univ _,pn,d⟩))
  have e : #(P.filter (H.Adj x)) = ∑ y ∈ P.erase x, entry H x y := by
    conv_lhs => rw [← insert_erase m,filter_insert,if_neg (H.loopless.irrefl x),card_filter]
    rfl
  rw [e]
  have := card_erase_of_mem m
  omega

namespace UGraph
variable [Fintype E] (G : UGraph V E)

theorem size_univ (s : G.Simple) [DecidableRel (G.toSimpleGraph s).Adj] :
    G.size = edgesOn (G.toSimpleGraph s) univ := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← G.handshaking,induced_count]
  apply sum_congr rfl
  intro x _
  rw [G.simple_degree s,← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
  rfl

theorem cycle_of_size (s : G.Simple) (many : G.order ≤ G.size) : ∃ n, Chain.CycleLength G.step n := by
  classical
  let H := G.toSimpleGraph s
  obtain ⟨P,ne,lo⟩ := dense_core H G.vertices (many.trans_eq (G.size_univ s))
  let R := fun e (a b : P) => G.step e a b
  have bound (x : P) : 2 + 1 ≤ ({x} ∪ {y | ∃ e, R e y x} : Set P).ncard := by
    let S : Set P := {x} ∪ {y | ∃ e, R e y x}
    change _ ≤ S.ncard
    rw [← Set.ncard_image_of_injective S (Subtype.val_injective (p := fun v => v ∈ P))]
    have sub : (↑(insert x.val (P.filter (H.Adj x.val))) : Set V) ⊆ Subtype.val '' S := by
      intro v hv
      rcases mem_insert.mp hv with rfl|a
      · exact ⟨x,.inl rfl,rfl⟩
      obtain ⟨m,adj⟩ := mem_filter.mp a
      exact ⟨⟨v,m⟩,.inr (G.adj_symm adj),rfl⟩
    refine le_trans ?_ (Set.ncard_le_ncard sub)
    rw [Set.ncard_coe_finset,card_insert_of_notMem
      (fun m => H.loopless.irrefl x.val (mem_filter.mp m).2)]
    exact Nat.succ_le_succ (lo x x.property)
  obtain ⟨a,b,p,e,h,nd,l⟩ := Chain.far_incoming (R := R) ne.coe_sort (by decide : 0 < 2) bound
  obtain ⟨q,m,len⟩ := p.map_vertices (T := G.step) (Subtype.val : P → V) (fun f _ _ hf => ⟨f,hf⟩)
  have ndq : q.Simple := by rw [Chain.Simple,m];exact List.Nodup.map Subtype.val_injective nd
  exact ⟨q.length+1,b,.cons e h q,Chain.cycle_cons (ends := G.ends) (fun _ _ _ a => a)
    h q ndq (by omega),rfl⟩

theorem two_regular_spanning (s : G.Simple) (c : G.Connected) (d : G.Regular 2) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ (∀ v, v ∈ p.vertices) ∧ (∀ e, e ∈ p.edges) := by
  classical
  have eq : G.order = G.size := by have := G.regular_count d; omega
  obtain ⟨_,x,p,hp,rfl⟩ := G.cycle_of_size s eq.le
  let S := p.vertices.tail.toFinset
  let A := p.edges.toFinset
  have cardA : #A = p.length := List.toFinset_card_of_nodup hp.2.2
  have cardS : #S = p.length := by
    unfold S
    rw [List.toFinset_card_of_nodup hp.2.1,List.length_tail,p.length_vertices,Nat.add_sub_cancel]
  have endpoint (e : E) (m : e ∈ A) (v : V) (h : G.Inc e v) : v ∈ S :=
    List.mem_toFinset.mpr (hp.mem_tail (p.vertex_of_edge (ends := G.ends)
      (fun _ _ _ a => a) (List.mem_toFinset.mp m) h))
  let f (e : E) := ∑ v ∈ S, multiplicity v (G.ends e)
  have onA (e : E) (m : e ∈ A) : f e = 2 := by
    refine (sum_subset (subset_univ S) ?_).trans (multiplicity_sum _)
    intro v _ out
    rw [G.mult_inc s.1,if_neg (fun h => out (endpoint e m v h))]
  have total : ∑ e, f e = ∑ e ∈ A, f e := by
    rw [sum_congr (s₁ := A) rfl onA,sum_const,smul_eq_mul,cardA]
    unfold f
    rw [sum_comm]
    change ∑ v ∈ S, G.degree v = _
    simp only [d _,sum_const,smul_eq_mul,cardS]
  have all (v : V) : v ∈ S := by
    by_contra out
    have mx : x ∈ S := List.mem_toFinset.mpr (hp.mem_tail p.start_mem)
    obtain ⟨e,u,hu,w,hw,r⟩ := G.connected_iff_cut.mp c (↑S) ⟨x,mx⟩ ⟨v,out⟩
    have miss : e ∉ A := fun m => hw (endpoint e m w (by rw [Inc,r];simp))
    have nz : 0 < f e := by
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨u,hu,?_⟩
      rw [G.mult_inc s.1,if_pos (show G.Inc e u by rw [Inc,r];simp)]
      decide
    have le : ∑ a ∈ insert e A, f a ≤ ∑ a, f a := sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert miss,total] at le
    omega
  have full : S = univ := eq_univ_of_forall all
  have allE : A = univ := by
    apply eq_univ_of_card
    rw [cardA,← cardS,full,card_univ]
    exact eq
  exact ⟨x,p,hp,fun v => List.mem_of_mem_tail (List.mem_toFinset.mp (all v)),
    fun e => List.mem_toFinset.mp (show e ∈ A by rw [allE];exact mem_univ _)⟩

end UGraph
end Xu
