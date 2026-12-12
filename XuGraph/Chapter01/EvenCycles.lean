import XuGraph.Chapter01.CycleLengths
import XuGraph.Chapter01.LineGraph

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y : V}

theorem deleted_simple (s : G.Simple) (e : E) : (G.deletedEdge e).Simple :=
  ⟨fun a => s.1 a.val,fun _ _ h => Subtype.ext (s.2 h)⟩

theorem restore_walk {e : E} (p : (G.deletedEdge e).Walk x y) :
    ∃ q : G.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges.map Subtype.val := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons a h p ih =>
    obtain ⟨q,v,w⟩ := ih
    exact ⟨.cons a.val h q,congrArg (List.cons _) v,congrArg (List.cons _) w⟩

theorem restore_even {e : E} (p : (G.deletedEdge e).Walk x x) (hp : p.EvenCycle) :
    ∃ q : G.Walk x x, q.EvenCycle ∧ e ∉ q.edges := by
  obtain ⟨q,m,n⟩ := G.restore_walk p
  have l : q.length = p.length := by rw [Chain.length,n,List.length_map];rfl
  refine ⟨q,⟨⟨l.symm ▸ hp.1.1,?_,?_⟩,l.symm ▸ hp.2⟩,?_⟩
  · rw [m]
    exact hp.1.2.1
  · rw [Chain.Trail,n]
    exact List.Nodup.map Subtype.val_injective hp.1.2.2
  rw [n]
  rintro mem
  obtain ⟨a,_,val⟩ := List.mem_map.mp mem
  exact a.property val

variable [Fintype E] [DecidableEq V]

theorem degree_deleted [DecidableEq E] (s : G.Simple) (e : E) (v : V) :
    (G.deletedEdge e).degree v + (if G.Inc e v then 1 else 0) = G.degree v := by
  rw [← G.mult_inc s.1,degree,degree,← sum_erase_add univ
    (fun a => multiplicity v (G.ends a)) (mem_univ e)]
  rw [sum_subtype (univ.erase e) (p := fun a => a ≠ e) (by simp)]
  rfl

variable [Fintype V]

theorem third_endpoint (s : G.Simple) (p : G.Walk x y) (hm : p.MaximalLength)
    (d : 2 ≤ G.degree x) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ ∃ q : G.Walk z y, q.MaximalLength := by
  classical
  have many : 1 < #(G.firstSet p) := d.trans_eq (G.endpoint_sets s p hm).1.symm
  obtain ⟨z,m,ne⟩ := exists_mem_ne many x
  have ny : z ≠ y := fun eq => p.last_not_predecessor (G.Adj x) hm.1 (eq ▸ m)
  obtain ⟨b,⟨e,he⟩,l,r,eq⟩ := p.predecessors_split (G.Adj x) m
  let l' := l.reverse (fun _ _ _ h => h.trans Sym2.eq_swap)
  let q : G.Walk z y := l'.append (.cons e he r)
  have perm : q.vertices.Perm p.vertices := by
    unfold q l'
    rw [Chain.splice_vertices,Chain.reverse_vertices,eq]
    exact List.Perm.append (List.reverse_perm _) (.refl _)
  refine ⟨z,ne,ny,q,perm.nodup_iff.mpr hm.1,?_⟩
  intro a b u hu
  have len := perm.length_eq
  rw [Chain.length_vertices,Chain.length_vertices] at len
  exact (hm.2 u hu).trans (Nat.le_of_succ_le_succ len.ge)

theorem triple_after_deletion [DecidableEq E] (s : G.Simple) (d : 3 ≤ G.minDegree)
    (e : E) : (G.deletedEdge e).CycleTriple := by
  let H := G.deletedEdge e
  have hs := G.deleted_simple s e
  have deg (v : V) : 2 ≤ H.degree v ∧ (¬ G.Inc e v → 3 ≤ H.degree v) := by
    have lo := d.trans (show G.minDegree ≤ G.degree v from inf'_le G.degree (mem_univ _))
    rw [← G.degree_deleted s e] at lo
    unfold H
    constructor
    · split at lo <;> omega
    intro ne
    rw [if_neg ne,add_zero] at lo
    exact lo
  obtain ⟨x,y,p,hm⟩ := Chain.maximum H.vertices H.step
  by_cases nx : G.Inc e x
  case neg => exact H.triple_at_start hs p hm ((deg x).2 nx)
  by_cases ny : G.Inc e y
  case neg =>
    have rev := p.reverse_max (fun _ _ _ h => h.trans Sym2.eq_swap) hm
    exact H.triple_at_start hs _ rev ((deg y).2 ny)
  obtain ⟨z,zx,zy,q,hq⟩ := H.third_endpoint hs p hm (deg x).1
  have pos : 0 < p.length := by
    by_contra! le
    have small := (hm.2 q hq.1).trans le
    exact zy (q.zero_endpoints (Nat.eq_zero_of_le_zero small))
  have eq := (Sym2.mem_and_mem_iff (p.simple_endpoints hm.1 pos)).mp ⟨nx,ny⟩
  have nz : ¬ G.Inc e z := by
    rw [Inc,eq,Sym2.mem_iff]
    exact fun m => m.elim zx zy
  exact H.triple_at_start hs q hq ((deg z).2 nz)

theorem even_avoiding (s : G.Simple) (d : 3 ≤ G.minDegree) (e : E) :
    ∃ y, ∃ q : G.Walk y y, q.EvenCycle ∧ e ∉ q.edges := by
  classical
  obtain ⟨y,p,hp⟩ := (G.deletedEdge e).even_of_triple (G.triple_after_deletion s d e)
  exact ⟨y,G.restore_even p hp⟩

theorem two_even_cycles (s : G.Simple) (d : 3 ≤ G.minDegree) :
    ∃ x, ∃ p : G.Walk x x, ∃ y, ∃ q : G.Walk y y,
      p.EvenCycle ∧ q.EvenCycle ∧ ∃ e ∈ p.edges, e ∉ q.edges := by
  obtain ⟨x,p,hp⟩ := G.even_of_triple (G.triple_of_minDegree s d)
  obtain ⟨e,m⟩ := List.exists_mem_of_length_pos hp.1.1
  obtain ⟨y,q,hq,miss⟩ := G.even_avoiding s d e
  exact ⟨x,p,y,q,hp,hq,e,m,miss⟩

end Xu.UGraph
