import XuGraph.Chapter05.RingSuccessors
import XuGraph.Chapter05.Gallai
import XuGraph.Chapter05.Dominating
import XuGraph.Chapter01.BipartiteCriterion

namespace Xu
open Set

theorem Chain.follows_adj {V E : Type*} {R : E → V → V → Prop} {a b x y : V}
    {p : Chain R x y} (h : p.Follows a b) : ∃ e, R e a b := by
  obtain ⟨_,_,e,t,_⟩ := follows_cut h
  exact ⟨e,t⟩

namespace UGraph
variable {V E : Type*} {G : UGraph V E} {H : Subgraph G.Inc}

theorem Loopless.restrict (l : G.Loopless) (H : Subgraph G.Inc) : (G.restrict H).Loopless := by
  intro e i
  have h := (G.restrict H).pair e
  rw [Loop,h,Sym2.mk_isDiag_iff] at i
  apply l e.val
  rw [Loop,← G.restrict_ends H e,h,i]
  exact Sym2.mk_isDiag_iff.mpr rfl

theorem Bipartite.restriction (b : G.Bipartite) (H : Subgraph G.Inc) :
    ∃ f : H.verts → Bool, ∀ x y, (G.restrict H).Adj x y → f x ≠ f y := by
  obtain ⟨p,_,c⟩ := b
  exact ⟨fun v => p v.val,fun x y a => c _ _ (G.restrict_adj H _ _ a)⟩

theorem Bipartite.restrict (b : G.Bipartite) (m : (G.restrict H).NoIsolates) :
    (G.restrict H).Bipartite := by
  obtain ⟨f,h⟩ := b.restriction H
  obtain ⟨e⟩ := m.nonempty
  letI : Nontrivial H.verts := ⟨_,_,fun n =>
    h _ _ ⟨e,((G.restrict H).ends e).out_eq.symm⟩ (congrArg f n)⟩
  exact (G.restrict H).bipartite_of_coloring f h

theorem Bipartite.sub_alpha [Finite V] (b : G.Bipartite) (H : Subgraph G.Inc) :
    Nat.card H.verts ≤ 2*(G.restrict H).independenceNumber := by
  obtain ⟨f,h⟩ := b.restriction H
  obtain ⟨B⟩ := Sides.iff_bipartite.mpr b
  have m (c : Bool) : {x | f x = c}.ncard ≤ (G.restrict H).independenceNumber :=
    IndepOn.bound (G := G.restrict H) (fun _ i _ j a => h _ _ a ((show _ = c from i).trans (Eq.symm j)))
      (B.no_loops.restrict H)
  have s := ncard_union_le {x | f x = true} {x | f x = false}
  rw [show {x | f x = true} ∪ {x | f x = false} = univ by ext;simp,ncard_univ] at s
  have u := m true
  have v := m false
  omega

theorem successor_bound [Finite V] (l : G.Loopless) {f : V → V}
    (a : Function.Injective f) (g : ∀ x, G.Adj x (f x)) :
    2*G.independenceNumber ≤ Nat.card V := by
  obtain ⟨S,m⟩ := independent_max l
  have t : S.ncard ≤ Sᶜ.ncard := ncard_le_ncard_of_injOn f
    (fun x i j => m.1.onSet _ i _ j (g x)) a.injOn
  rw [m.number]
  have p := ncard_add_ncard_compl S
  omega

theorem odd_obstruction [Finite V] (l : G.Loopless) (c : Chain.HasOddCycle G.step) :
    ∃ H : Subgraph G.Inc, (G.restrict H).NoIsolates ∧
      2*(G.restrict H).independenceNumber < Nat.card H.verts := by
  classical
  obtain ⟨x,p,v,t⟩ := c
  let A := p.vertices.tail.toFinset
  let H := Subgraph.induced G.Inc A ⟨x,List.mem_toFinset.mpr (v.mem_tail p.start_mem)⟩
  have r (a : H.verts) : ∃ b : H.verts, p.Follows a.val b.val := by
    obtain ⟨b,h⟩ := p.follows_cycle (a := a.val) (List.mem_toFinset.mp a.property)
    exact ⟨⟨b,List.mem_toFinset.mpr (Chain.follows_tail h)⟩,h⟩
  choose f h using r
  have k (a : H.verts) : (G.restrict H).Adj a (f a) :=
    G.full_adj H (fun _ t => t) _ _ (Chain.follows_adj (h a))
  have u : Function.Injective f := by
    intro a b d
    exact Subtype.ext (Chain.same_previous v.2.1 (h a) (d.symm ▸ h b))
  refine ⟨H,fun a => ?_,?_⟩
  · obtain ⟨e,i⟩ := k a
    exact ⟨e,by rw [Inc,i];simp⟩
  have w : Nat.card H.verts = p.length := by
    change Nat.card (A : Set V) = _
    rw [Nat.card_coe_set_eq,ncard_coe_finset,List.toFinset_card_of_nodup v.2.1,
      List.length_tail,p.length_vertices,Nat.add_sub_cancel]
  have q := successor_bound (l.restrict H) u k
  obtain ⟨n,j⟩ := t
  omega

theorem bipartite_alpha [Finite V] [Nontrivial V] (l : G.Loopless) : G.Bipartite ↔
    ∀ H : Subgraph G.Inc, Nat.card H.verts ≤ 2*(G.restrict H).independenceNumber := by
  refine ⟨Bipartite.sub_alpha,fun h => G.bipartite_iff_no_odd.mpr ⟨inferInstance,fun c => ?_⟩⟩
  obtain ⟨H,_,t⟩ := odd_obstruction l c
  exact t.not_ge (h H)

theorem edge_half [Finite V] [Finite E] (l : G.Loopless) (m : G.NoIsolates) :
    Nat.card V ≤ 2*G.edgeCoverNumber := by
  haveI := m.nonempty
  obtain ⟨M,k⟩ := maximum_exists l
  have r := k.1.bound
  have t := gallai_edges l m
  rw [k.number] at t
  omega

theorem bipartite_edge [Finite V] [Finite E] [Nontrivial V] (l : G.Loopless) : G.Bipartite ↔
    ∀ H : Subgraph G.Inc, (G.restrict H).NoIsolates →
      (G.restrict H).independenceNumber = (G.restrict H).edgeCoverNumber := by
  refine ⟨fun b _ m => (b.restrict m).independence_eq_cover m,
    fun h => G.bipartite_iff_no_odd.mpr ⟨inferInstance,fun c => ?_⟩⟩
  obtain ⟨H,m,t⟩ := odd_obstruction l c
  rw [h H m] at t
  exact t.not_ge (edge_half (l.restrict H) m)

theorem small_part_exception :
    let G := emptyGraph Unit
    ¬G.Bipartite ∧
    (∀ H : Subgraph G.Inc, Nat.card H.verts ≤ 2*(G.restrict H).independenceNumber) ∧
    ∀ H : Subgraph G.Inc, (G.restrict H).NoIsolates →
      (G.restrict H).independenceNumber = (G.restrict H).edgeCoverNumber := by
  let G := emptyGraph Unit
  have l : G.Loopless := by rintro ⟨⟩
  refine ⟨fun h => ?_,fun H => ?_,fun H m => ?_⟩
  · obtain ⟨x,y,t⟩ := G.parts_nontrivial h
    exact t (Subsingleton.elim _ _)
  · have r := independence_pos (l.restrict H)
    have b : Nat.card H.verts ≤ 1 := by
      rw [Nat.card_coe_set_eq]
      exact ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    exact b.trans (r.trans (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨e⟩ := m.nonempty
  exact isEmptyElim e.val

end UGraph
end Xu
