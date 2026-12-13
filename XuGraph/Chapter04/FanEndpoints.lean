import XuGraph.Chapter04.FanTree
import XuGraph.Chapter04.PrescribedVertices
import XuGraph.Chapter01.EulerNetworks

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x : V} {Y : Finset V} {k : ℕ}

theorem Chain.Fan.touch {G : UGraph V E} (F : Chain.Fan G.step x Y k) {v : V} (t : v ∈ Y) :
    v ∈ F.support.verts ↔ v ∈ F.tips := by
  change v ∈ F.points.toFinset ↔ v ∈ F.tips
  rw [List.mem_toFinset,F.mem_points,Chain.Fan.tips,mem_image]
  constructor
  · rintro (rfl|⟨i,m⟩)
    · exact (F.outside t).elim
    exact ⟨i,mem_univ _,(F.first i v m t).symm⟩
  rintro ⟨i,_,rfl⟩
  exact .inr ⟨i,(F.branch i).end_mem⟩

theorem Chain.Fan.unused {G : UGraph V E} (F : Chain.Fan G.step x Y k) (l : k < Y.card) :
    ∃ v ∈ Y, v ∉ F.support.verts := by
  obtain ⟨v,i,j⟩ := exists_mem_notMem_of_card_lt_card (show F.tips.card < Y.card by rw [F.tip_count];exact l)
  exact ⟨v,i,mt (F.touch i).mp j⟩

theorem DGraph.fan_tree (D : DGraph V E) [Fintype V] [Fintype E] (F : Chain.Fan D.step x Y k) :
    ∃ H : Chain.Fan D.underlying.step x Y k, (D.underlying.restrict H.support).Tree ∧
      H.tip = F.tip ∧ ∀ i, (H.branch i).vertices = (F.branch i).vertices ∧
        (H.branch i).edges = (F.branch i).edges := by
  choose p m l using fun i => D.forget_walk (F.branch i)
  have r : ∀ i, (p i).Simple := by
    intro i
    rw [Chain.Simple,m]
    exact F.simple _
  let H : Chain.Fan D.underlying.step x Y k :=
    ⟨F.outside,F.tip,F.ends,p,r,fun i z h => F.first i z (m i ▸ h),
      fun i j d z a b => F.separate i j d z (m i ▸ a) (m j ▸ b)⟩
  exact ⟨H,H.tree,rfl,fun i => ⟨m i,l i⟩⟩

theorem UGraph.longer_than_k (G : UGraph V E) [Fintype V] (h : G.KConnected k) (p : 2 ≤ k) :
    ∃ v, ∃ q : G.Walk v v, q.IsCycle ∧ k < q.length := by
  have t := (G.k_joined.mp h).1
  obtain ⟨v,q,c,l⟩ := G.twice_connectivity h p
  exact ⟨v,q,c,by omega⟩

theorem UGraph.restrict_walk {G : UGraph V E} {B : Subgraph G.Inc} {y : V}
    (p : G.Walk x y) (m : ∀ e ∈ p.edges, e ∈ B.edges) (a : x ∈ B.verts) (b : y ∈ B.verts) :
    ∃ q : (G.restrict B).Walk ⟨x,a⟩ ⟨y,b⟩, q.vertices.map Subtype.val = p.vertices := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons x z y e h p ih =>
    have t := m _ List.mem_cons_self
    have u : z ∈ B.verts := B.closed t (by rw [Inc,h];simp)
    obtain ⟨q,v⟩ := ih (fun _ i => m _ (List.mem_cons_of_mem _ i)) u b
    have r : (G.restrict B).ends ⟨e,t⟩ = s(⟨x,a⟩,⟨z,u⟩) := by
      apply Sym2.map.injective Subtype.val_injective
      rw [G.restrict_ends]
      exact h
    exact ⟨.cons _ r q,congrArg (List.cons _) v⟩

theorem Chain.Fan.unique_route {G : UGraph V E} [Fintype V] [Fintype E]
    (F : Chain.Fan G.step x Y k) (a b : F.support.verts)
    (u : a.val ∈ Y) (v : b.val ∈ Y) (d : a ≠ b) :
    ∃! p : (G.restrict F.support).Walk a b, p.Path ∧ x ∈ p.vertices.map Subtype.val := by
  obtain ⟨i,_,hi⟩ := mem_image.mp ((F.touch u).mp a.property)
  obtain ⟨j,_,hj⟩ := mem_image.mp ((F.touch v).mp b.property)
  have n : i ≠ j := fun t => d (Subtype.ext (hi.symm.trans ((congrArg F.tip t).trans hj)))
  have lift (c : F.support.verts) (l : Fin k) (h : F.tip l = c.val) :
      ∃ p : G.Walk x c.val, p.Simple ∧ (∀ e ∈ p.edges, e ∈ F.support.edges) ∧
        p.vertices = (F.branch l).vertices := by
    rw [← h]
    exact ⟨F.branch l,F.simple l,fun e t => List.mem_toFinset.mpr ((F.mem_links e).mpr ⟨l,t⟩),rfl⟩
  obtain ⟨p,hp,ep,rp⟩ := lift a i hi
  obtain ⟨q,hq,eq,rq⟩ := lift b j hj
  let s := (p.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))).append q
  have t : s.Simple := by
    unfold s
    rw [Simple,append_vertices_full,reverse_vertices,List.nodup_append']
    refine ⟨List.nodup_reverse.mpr hp,(q.simple_tail hq).2,List.disjoint_left.mpr ?_⟩
    intro w l r
    have z := F.separate i j n w (rp ▸ List.mem_reverse.mp l) (rq ▸ List.mem_of_mem_tail r)
    exact (q.simple_tail hq).1 (z ▸ r)
  have m : ∀ e ∈ s.edges, e ∈ F.support.edges := by
    simp only [s,append_edges,reverse_edges,List.mem_append,List.mem_reverse]
    exact fun e h => h.elim (ep _) (eq _)
  obtain ⟨w,g⟩ := UGraph.restrict_walk s m a.property b.property
  have simple : w.Simple := List.Nodup.of_map _ (by rw [g];exact t)
  have path := w.simple_path (ends := (G.restrict F.support).ends) (fun _ _ _ r => r) simple
  refine ⟨w,⟨path,?_⟩,fun p h => ((G.restrict F.support).tree_unique_path.mp F.tree).2 a b d
    |>.unique h.1 path⟩
  rw [g]
  exact (mem_append _ _ _).mpr (.inr q.start_mem)

end Xu
