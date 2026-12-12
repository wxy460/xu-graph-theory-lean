import XuGraph.Chapter02.DepthOrientation
import XuGraph.Chapter01.EulerCut

namespace Xu
open Finset

variable {V E : Type*} {G : UGraph V E} {r x y z : V} {p : V → V} {d : V → ℕ}
  {D : DGraph V E} {F : Finset E} {e : E}

namespace DGraph

theorem lowest_cycle_arc (D : DGraph V E) (d : V → ℕ) (w : D.DirectedWalk x x) (h : w.IsCycle) :
    ∃ e ∈ w.edges, ∃ q : D.DirectedWalk (D.head e) (D.tail e),
      q.Simple ∧ (e :: q.edges).Perm w.edges ∧ ∀ a ∈ q.vertices, d (D.head e) ≤ d a := by
  classical
  have ne : w.edges.toFinset.Nonempty := by
    have t := h.1
    rwa [← card_pos,List.toFinset_card_of_nodup h.2.2]
  obtain ⟨i,m,low⟩ := exists_min_image w.edges.toFinset (fun i => d (D.head i)) ne
  have u := List.mem_toFinset.mp m
  obtain ⟨a,b,t,l,g,eq⟩ := w.split_step u
  let v := g.append l
  have perm : (i :: v.edges).Perm w.edges := by
    rw [eq]
    unfold v
    rw [Chain.append_edges,Chain.append_edges,Chain.edges]
    exact List.perm_append_comm (l₁ := i :: g.edges) (l₂ := l.edges)
  have vp : v.vertices.Perm w.vertices.tail := by
    rw [D.head_sequence,D.head_sequence,List.tail_cons]
    have head : D.head i = b := congrArg Prod.snd t
    simpa only [List.map_cons,head] using perm.map D.head
  refine ⟨i,u,?_⟩
  rw [show D.head i = b from congrArg Prod.snd t,show D.tail i = a from congrArg Prod.fst t]
  refine ⟨v,vp.nodup_iff.mpr h.2.1,perm,fun j n => ?_⟩
  have t' := vp.mem_iff.mp n
  rw [D.head_sequence,List.tail_cons,List.mem_map] at t'
  obtain ⟨f,k,rfl⟩ := t'
  exact (show D.head i = b from congrArg Prod.snd t) ▸ low f (List.mem_toFinset.mpr k)

theorem restrict_projection (D : DGraph V E) (w : (D.onEdges F).DirectedWalk x y) :
    ∃ q : D.DirectedWalk x y, q.vertices = w.vertices ∧ q.edges = w.edges.map Subtype.val := by
  induction w with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons a t w ih =>
    obtain ⟨q,v,m⟩ := ih
    exact ⟨.cons a.val t q,congrArg (List.cons _) v,congrArg (List.cons _) m⟩

theorem cycle_along [DecidableEq E] (D : DGraph V E)
    (h : (D.onEdges F).Reaches (D.head e) (D.tail e)) :
    ∃ C ⊆ insert e F, Chain.CycleEdges D.step C ∧ e ∈ C := by
  obtain ⟨q⟩ := Chain.of_reach (R := (D.onEdges F).step) h
  obtain ⟨v,nd,_,_⟩ := q.erase_repetitions
  obtain ⟨u,a,b⟩ := D.restrict_projection v
  let w : D.DirectedWalk (D.tail e) (D.tail e) := .cons e rfl u
  have c := D.directed_cycle w (Nat.succ_pos _) (show u.vertices.Nodup by rw [a];exact nd)
  refine ⟨w.edges.toFinset,?_,⟨_,w,c,fun _ => List.mem_toFinset⟩,
    List.mem_toFinset.mpr List.mem_cons_self⟩
  intro f m
  rcases List.mem_cons.mp (List.mem_toFinset.mp m) with rfl|n
  · exact mem_insert_self _ _
  change f ∈ u.edges at n
  rw [b,List.mem_map] at n
  obtain ⟨i,_,rfl⟩ := n
  exact mem_insert_of_mem i.property

end DGraph

namespace DepthTree

theorem Follows.descend (f : Follows r p D F)
    (w : D.DirectedWalk x y) (nd : w.Simple)
    (above : ∀ a ∈ w.vertices, Anc r p a x → a = x) : ∀ i ∈ w.edges, i ∈ F := by
  induction w with
  | nil => simp [Chain.edges]
  | @cons a b c i s w ih =>
    obtain ⟨out,simple⟩ := List.nodup_cons.mp nd
    have first : i ∈ F ∧ Child r p a b := by
      rcases f s with t|⟨_,k,_⟩
      · exact t
      have eq := above b (List.mem_cons_of_mem _ w.start_mem) k
      exact (out (eq ▸ w.start_mem)).elim
    intro j m
    rcases List.mem_cons.mp m with rfl|n
    · exact first.1
    apply ih simple _ j n
    intro v u anc
    cases anc with
    | refl => rfl
    | tail l k =>
      have eq := k.2.symm.trans first.2.2
      have z := above v (List.mem_cons_of_mem _ u) (eq ▸ l)
      exact (out (z ▸ u)).elim

theorem Follows.single_back_edge [DecidableEq E] (f : Follows r p D F) (h : Levels G r p d)
    {C : Finset E} (cyc : Chain.CycleEdges D.step C) :
    ∃ e ∉ F, e ∈ C ∧ C ⊆ insert e F := by
  obtain ⟨x,w,c,m⟩ := cyc
  obtain ⟨e,me,q,nd,perm,low⟩ := D.lowest_cycle_arc d w c
  have out : e ∉ F := by
    intro l
    have a := ((f (e := e) (x := D.tail e) (y := D.head e) rfl).resolve_right
      (fun k => k.1 l)).2
    have := low _ q.end_mem
    have := h.rise a
    omega
  have above : ∀ v ∈ q.vertices, Anc r p v (D.head e) → v = D.head e := by
    intro v n anc
    by_contra ne
    exact (not_lt_of_ge (low v n)) (h.strict anc ne)
  refine ⟨e,out,(m e).mpr me,fun j u => ?_⟩
  exact mem_insert.mpr ((List.mem_cons.mp (perm.mem_iff.mpr ((m j).mp u))).imp_right
    (f.descend q nd above j))

theorem orientation_cycles [Fintype V] [Fintype E] [DecidableEq E]
    (G : UGraph V E) (s : G.Simple) (c : G.Connected) (r : V) :
    ∃ (D : DGraph V E) (F : Finset E), G.IsOrientation D ∧ D.SpanningOutTree r F ∧
      (∀ e ∉ F, ∃ C ⊆ insert e F, Chain.CycleEdges D.step C ∧ e ∈ C) ∧
      ∀ C, Chain.CycleEdges D.step C → ∃ e ∉ F, e ∈ C ∧ C ⊆ insert e F := by
  obtain ⟨D,F,p,d,o,t,h,f⟩ := exists_orientation G s c r
  refine ⟨D,F,o,t,fun e n => D.cycle_along ?_,fun _ cyc => f.single_back_edge h cyc⟩
  have back := ((f (e := e) (x := D.tail e) (y := D.head e) rfl).resolve_left
    fun u => n u.1).2.1
  exact f.reaches h o back

end DepthTree
end Xu
