import XuGraph.Chapter01.HamiltonBipartite
import XuGraph.Chapter01.GirthFour
import XuGraph.Chapter01.HamiltonLongPath
import XuGraph.Chapter01.MinimumCycles

namespace Xu.Chain
variable {V E : Type*} {R : E → V → V → Prop} {x y : V}

theorem LongestCycle.start_at {p : Chain R x x} (h : p.LongestCycle) (m : y ∈ p.vertices) :
    ∃ q : Chain R y y, q.LongestCycle ∧ q.length = p.length ∧
      ∀ v, v ∈ q.vertices ↔ v ∈ p.vertices := by
  obtain ⟨l,r,rfl⟩ := p.split_vertex m
  have len : (r.append l).length = (l.append r).length := by
    rw [append_length,append_length,add_comm]
  have v := h.1.2.1
  have e := h.1.2.2
  rw [tail_append] at v
  rw [Trail,append_edges] at e
  refine ⟨r.append l,⟨⟨len.symm ▸ h.1.1,?_,?_⟩,fun n hn => (h.2 n hn).trans_eq len.symm⟩,
    len,fun u => ?_⟩
  · rw [tail_append]
    exact List.perm_append_comm.nodup_iff.mpr v
  · rw [Trail,append_edges]
    exact List.perm_append_comm.nodup_iff.mpr e
  rw [mem_append,mem_append,or_comm]

end Xu.Chain

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E) {x y z t : V} {e : E}
  {a : G.step e t x} {p : G.Walk x t}

theorem longer_impossible (s : G.Simple) (h : (Chain.cons e a p).LongestCycle)
    (q : G.Walk x z) (nd : q.Simple) (gt : p.length < q.length) (adj : G.Adj z x) : False := by
  have n : 3 ≤ p.length + 1 := G.simple_cycle_lower s _ h.1
  obtain ⟨d,r⟩ := adj
  have cy := Chain.cycle_cons (ends := G.ends) (fun _ _ _ b => b) r q nd (by omega)
  have le : q.length+1 ≤ p.length+1 := h.2 _ ⟨z,.cons d r q,cy,rfl⟩
  omega

theorem missed_first (s : G.Simple) (h : (Chain.cons e a p).LongestCycle)
    (out : y ∉ p.vertices) (ty : G.Adj t y) : ¬ G.Adj y x := by
  obtain ⟨d,r⟩ := ty
  apply G.longer_impossible s h (p.snoc d r)
  · rw [Chain.Simple,Chain.snoc_vertices,List.nodup_append]
    exact ⟨h.1.2.1,List.nodup_singleton _,fun u m v n eq =>
      out ((eq.trans (List.mem_singleton.mp n)) ▸ m)⟩
  rw [Chain.snoc,Chain.append_length]
  exact Nat.lt_succ_self _

variable [DecidableEq V]

noncomputable def neighborsOn (C : Finset V) (y : V) := C.filter (G.Adj y)

theorem ring_sets (s : G.Simple) (h : (Chain.cons e a p).LongestCycle)
    (out : y ∉ p.vertices) (ty : G.Adj t y) :
    #(G.firstSet p ∪ G.neighborsOn p.vertices.toFinset y) ≤ p.length+1 ∧
    #(G.firstSet p ∩ G.neighborsOn p.vertices.toFinset y) = 0 := by
  have nd : p.Simple := h.1.2.1
  constructor
  · have sub : G.firstSet p ∪ G.neighborsOn p.vertices.toFinset y ⊆ p.vertices.toFinset :=
      union_subset (p.predecessors_sub _) (filter_subset ..)
    exact (card_le_card sub).trans_eq (p.support_size nd)
  rw [card_eq_zero,← disjoint_iff_inter_eq_empty,disjoint_left]
  intro u hu m
  obtain ⟨w,xw,l,r,eq⟩ := p.predecessors_split (G.Adj x) hu
  obtain ⟨d,uy⟩ := G.adj_symm (mem_filter.mp m).2
  obtain ⟨f,yt⟩ := G.adj_symm ty
  let rev := r.reverse (fun _ _ _ b => b.trans (Sym2.eq_swap ..))
  let q : G.Walk x w := l.append (.cons d uy (.cons f yt rev))
  have perm : q.vertices.Perm (y :: p.vertices) := by
    unfold q rev
    rw [Chain.splice_vertices,Chain.vertices,Chain.reverse_vertices,eq]
    exact (List.Perm.append (.refl _) (List.Perm.cons _ (List.reverse_perm _))).trans
      (List.perm_middle ..)
  apply G.longer_impossible s h q (perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨out,nd⟩)) _ (G.adj_symm xw)
  have len := perm.length_eq
  rw [q.length_vertices,List.length_cons,p.length_vertices] at len
  omega

theorem ring_degree (s : G.Simple) (h : (Chain.cons e a p).LongestCycle)
    (out : y ∉ p.vertices) (ty : G.Adj t y) :
    #(G.neighborsOn p.vertices.toFinset x) + #(G.neighborsOn p.vertices.toFinset y) =
      #(G.firstSet p ∪ G.neighborsOn p.vertices.toFinset y) ∧
    #(G.neighborsOn p.vertices.toFinset x) + #(G.neighborsOn p.vertices.toFinset y) ≤ p.length+1 := by
  obtain ⟨le,dis⟩ := G.ring_sets s h out ty
  have eq := card_union_add_card_inter (G.firstSet p) (G.neighborsOn p.vertices.toFinset y)
  have size : #(G.firstSet p) = #(G.neighborsOn p.vertices.toFinset x) := by
    have c := p.predecessors_count (G.Adj x) h.1.2.1
    rwa [if_neg (show ¬G.Adj x x from (G.toSimpleGraph s).loopless.irrefl x),Nat.add_zero] at c
  rw [dis,Nat.add_zero,size] at eq
  exact ⟨eq.symm,eq.symm.trans_le le⟩

variable [Fintype V]

theorem outside_degree (s : G.Simple) (h : (Chain.cons e a p).LongestCycle)
    (out : y ∉ p.vertices) (ty : G.Adj t y) :
    #(G.neighborsOn p.vertices.toFinsetᶜ x) + #(G.neighborsOn p.vertices.toFinsetᶜ y)
      ≤ G.order - (p.length+1) - 1 := by
  have miss := G.missed_first s h out ty
  have sub : G.neighborsOn p.vertices.toFinsetᶜ x ∪ G.neighborsOn p.vertices.toFinsetᶜ y ⊆
      (p.vertices.toFinsetᶜ).erase y := by
    intro u m
    rcases mem_union.mp m with m|m
    · obtain ⟨k,b⟩ := mem_filter.mp m
      exact mem_erase.mpr ⟨fun eq => miss (eq ▸ G.adj_symm b),k⟩
    obtain ⟨k,b⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨(show (G.toSimpleGraph s).Adj y u from b).ne.symm,k⟩
  have dis : Disjoint (G.neighborsOn p.vertices.toFinsetᶜ x) (G.neighborsOn p.vertices.toFinsetᶜ y) := by
    rw [disjoint_left]
    intro z m n
    obtain ⟨mz,xz⟩ := mem_filter.mp m
    have yz := (mem_filter.mp n).2
    have ne := (show (G.toSimpleGraph s).Adj y z from yz).ne
    have outz := List.mem_toFinset.not.mp (mem_compl.mp mz)
    obtain ⟨d,hd⟩ := ty
    obtain ⟨f,hf⟩ := yz
    let q := (p.snoc d hd).snoc f hf
    have nd : q.Simple := by
      unfold q
      rw [Chain.Simple,Chain.snoc_vertices,Chain.snoc_vertices,List.nodup_append,List.nodup_append]
      refine ⟨⟨h.1.2.1,List.nodup_singleton _,fun u m v n e =>
        out ((e.trans (List.mem_singleton.mp n)) ▸ m)⟩,List.nodup_singleton _,?_⟩
      intro u m v n e
      have eq := e.trans (List.mem_singleton.mp n)
      rw [eq,List.mem_append,List.mem_singleton] at m
      exact m.elim outz ne.symm
    apply G.longer_impossible s h q nd _ (G.adj_symm xz)
    unfold q
    rw [Chain.snoc,Chain.snoc,Chain.append_length,Chain.append_length]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have bound := card_le_card sub
  rwa [card_union_of_disjoint dis,card_erase_of_mem (mem_compl.mpr (List.mem_toFinset.not.mpr out)),
    card_compl,p.support_size h.1.2.1] at bound

variable [Fintype E]

theorem degree_split (s : G.Simple) (C : Finset V) (v : V) :
    #(G.neighborsOn C v) + #(G.neighborsOn Cᶜ v) = G.degree v := by
  have dis : Disjoint (G.neighborsOn C v) (G.neighborsOn Cᶜ v) :=
    disjoint_left.mpr fun _ m n => mem_compl.mp (mem_filter.mp n).1 (mem_filter.mp m).1
  rw [← card_union_of_disjoint dis,neighborsOn,neighborsOn,← filter_union,union_compl]
  exact G.lastSet_card s v

theorem ore_obstruction (s : G.Simple) (h : (Chain.cons e a p).LongestCycle)
    (out : y ∉ p.vertices) (ty : G.Adj t y) :
    x ≠ y ∧ ¬G.Adj x y ∧ G.degree x + G.degree y < G.order := by
  refine ⟨fun eq => out (eq ▸ p.start_mem),fun m => G.missed_first s h out ty (G.adj_symm m),?_⟩
  have c := (G.ring_degree s h out ty).2
  have r := G.outside_degree s h out ty
  have small := card_lt_iff_ne_univ p.vertices.toFinset |>.mpr
    (fun eq => out (List.mem_toFinset.mp (eq.symm ▸ mem_univ y)))
  rw [p.support_size h.1.2.1] at small
  rw [← G.degree_split s p.vertices.toFinset x,← G.degree_split s p.vertices.toFinset y]
  unfold order at r ⊢
  omega

theorem ore_min_two (s : G.Simple) (n : 3 ≤ G.order)
    (high : ∀ x y, x ≠ y → ¬G.Adj x y → G.order ≤ G.degree x + G.degree y) :
    2 ≤ G.minDegree := by
  unfold minDegree minValue
  rw [le_inf'_iff]
  intro x _
  by_contra! low
  let H := G.toSimpleGraph s
  have dx : H.degree x = G.degree x := (G.simple_degree s x).symm
  have size : #(insert x (H.neighborFinset x)) < Fintype.card V := by
    rw [card_insert_of_notMem (by simp),SimpleGraph.card_neighborFinset_eq_degree,dx]
    unfold order at n
    omega
  obtain ⟨y,hy⟩ : ∃ y, y ∉ insert x (H.neighborFinset x) := by
    by_contra! full
    exact (card_lt_iff_ne_univ _).mp size (eq_univ_of_forall full)
  rw [mem_insert,SimpleGraph.mem_neighborFinset,not_or] at hy
  have h := high x y (Ne.symm hy.1) hy.2
  have sub : insert x (insert y (H.neighborFinset y)) ⊆ univ := subset_univ _
  have le := card_le_card sub
  have miss : x ∉ insert y (H.neighborFinset y) := by
    rw [mem_insert,SimpleGraph.mem_neighborFinset]
    exact not_or.mpr ⟨Ne.symm hy.1,fun m => hy.2 m.symm⟩
  rw [card_insert_of_notMem miss,card_insert_of_notMem (by simp),
    SimpleGraph.card_neighborFinset_eq_degree,card_univ] at le
  have dy : H.degree y = G.degree y := (G.simple_degree s y).symm
  unfold order at h
  omega

theorem ore_longest_cycle (s : G.Simple) (n : 3 ≤ G.order)
    (high : ∀ x y, x ≠ y → ¬G.Adj x y → G.order ≤ G.degree x + G.degree y) :
    G.Hamiltonian := by
  have c := G.traceable_connected s (fun x y d m => (Nat.sub_le _ 1).trans (high x y d m))
  obtain ⟨z,q,hq⟩ :=
    (Chain.extrema (not_not.mpr (G.cycle_of_minDegree (G.ore_min_two s n high)))).2
  by_contra no
  have out : {v | v ∈ q.vertices}ᶜ.Nonempty := by
    by_contra! none
    exact no ⟨z,q,hq.1,fun v => by simpa using (show v ∈ ({v | v ∈ q.vertices} : Set V)ᶜᶜ by rw [none];simp)⟩
  obtain ⟨i,t,mt,y,hy,step⟩ := G.connected_iff_cut.mp c {v | v ∈ q.vertices}
    ⟨z,q.start_mem⟩ out
  obtain ⟨w,hw,_,same⟩ := hq.start_at (y := t) mt
  cases w with
  | nil => exact Nat.lt_irrefl 0 hw.1.1
  | @cons _ x _ e a p =>
    have ny : y ∉ p.vertices := fun m => hy ((same y).mp (List.mem_cons_of_mem t m))
    obtain ⟨ne,miss,lt⟩ := G.ore_obstruction s hw ny ⟨i,step⟩
    exact lt.not_ge (high x y ne miss)

end Xu.UGraph
