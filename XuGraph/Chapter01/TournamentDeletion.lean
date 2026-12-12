import XuGraph.Chapter01.Moon

namespace Xu
open Finset
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E) {S : Set V} (h : S.Nonempty)

abbrev induce (h : S.Nonempty) : DGraph S (Subgraph.induced D.Inc S h).edges :=
  D.restrict (Subgraph.induced D.Inc S h)

theorem induce_arc (a b : S) : (D.induce h).Arc a b ↔ D.Arc a b := by
  constructor
  · rintro ⟨e,k⟩
    exact ⟨e.val,congrArg (Prod.map Subtype.val Subtype.val) k⟩
  rintro ⟨e,k⟩
  have ta : D.tail e = a := congrArg Prod.fst k
  have hb : D.head e = b := congrArg Prod.snd k
  have m : ∀ z, D.Inc e z → z ∈ S := by
    rintro z (r|r)
    · rw [← r,ta]
      exact a.property
    rw [← r,hb]
    exact b.property
  exact ⟨⟨e,m⟩,Prod.ext (Subtype.ext ta) (Subtype.ext hb)⟩

theorem induce_tournament (t : D.Tournament) : (D.induce h).Tournament := by
  let A := D.induce h
  have eq (e : (Subgraph.induced D.Inc S h).edges) :
      (A.underlying.ends e).map Subtype.val = D.underlying.ends e.val := rfl
  refine ⟨⟨fun e loop => t.1.1 e.val ?_,fun e f same => Subtype.ext (t.1.2 ?_)⟩,?_⟩
  · exact congrArg Subtype.val (show A.tail e = A.head e from loop)
  · rw [← eq,← eq,same]
  · intro a b ne
    rw [underlying_adj]
    exact (D.comparable t a b (fun e => ne (Subtype.ext e))).imp
      (D.induce_arc h _ _).mpr (D.induce_arc h _ _).mpr

theorem induce_reaches (p : D.DirectedWalk x y) (sub : ∀ z ∈ p.vertices, z ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) : (D.induce h).Reaches ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction p with
  | nil => exact .refl
  | @cons a b c e k p ih =>
    have bs := sub b (List.mem_cons_of_mem _ p.start_mem)
    exact Relation.ReflTransGen.head ((D.induce_arc h ⟨a,hx⟩ ⟨b,bs⟩).mpr ⟨e,k⟩)
      (ih (fun z m => sub z (List.mem_cons_of_mem _ m)) bs hy)

theorem induce_cycle {n : ℕ} (c : Chain.CycleLength (D.induce h).step n) :
    Chain.CycleLength D.step n := by
  obtain ⟨u,p,hp,rfl⟩ := c
  obtain ⟨q,m,l⟩ := p.map_vertices (T := D.step) (Subtype.val : S → V)
    (fun e a b k => (D.induce_arc h a b).mp ⟨e,k⟩)
  refine ⟨u,q,D.directed_cycle q (l.symm ▸ hp.1) ?_,l⟩
  rw [m,← List.map_tail]
  exact hp.2.1.map Subtype.val_injective

theorem strong_cycle_support (u : V) (p : D.DirectedWalk u u)
    (support : ∀ z, z ∈ p.vertices ↔ z ∈ S) : (D.induce h).Strong := by
  intro a b
  obtain ⟨_,r,_,rs,_⟩ := p.split_at ((support a).mpr a.property)
  obtain ⟨l,_,ls,_,_⟩ := p.split_at ((support b).mpr b.property)
  have hu := (support u).mp p.start_mem
  exact (D.induce_reaches h r (fun z m => (support z).mp (rs.subset m)) a.property hu).trans
    (D.induce_reaches h l (fun z m => (support z).mp (ls.subset m)) hu b.property)

def Removable (v : V) := ∃ hv : ({v} : Set V)ᶜ.Nonempty,
  (D.restrict (Subgraph.deleteVertices D.Inc {v} hv)).Strong

variable [Fintype V]

theorem removable_other (t : D.Tournament) (s : D.Strong) (n : 4 ≤ Fintype.card V) (u : V) :
    ∃ v, v ≠ u ∧ D.Removable v := by
  classical
  obtain ⟨p,hp,len⟩ := D.moon t s u (Fintype.card V - 1) (by omega) (by omega)
  obtain ⟨v,out⟩ := hp.outside (by omega)
  have ne : v ≠ u := fun eq => out (eq.symm ▸ p.start_mem)
  have hv : ({v} : Set V)ᶜ.Nonempty := ⟨u,ne.symm⟩
  refine ⟨v,ne,hv,D.strong_cycle_support hv u p ?_⟩
  have all : insert v p.vertices.tail.toFinset = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem (by
      intro m
      exact out (List.mem_of_mem_tail (List.mem_toFinset.mp m))),
      List.toFinset_card_of_nodup hp.2.1,List.length_tail,p.length_vertices,Nat.add_sub_cancel,len]
    omega
  intro z
  refine ⟨fun m eq => out ((show z = v from eq) ▸ m),fun away => ?_⟩
  have m := mem_univ z
  rw [← all,mem_insert] at m
  exact List.mem_of_mem_tail (List.mem_toFinset.mp (m.resolve_left away))

theorem two_removable (t : D.Tournament) (s : D.Strong) (n : 4 ≤ Fintype.card V) :
    ∃ A : Finset V, 2 ≤ #A ∧ ∀ x ∈ A, D.Removable x := by
  classical
  obtain ⟨u⟩ := D.vertices
  obtain ⟨v,_,hv⟩ := D.removable_other t s n u
  obtain ⟨w,ne,hw⟩ := D.removable_other t s n v
  refine ⟨{w,v},by simp [ne],?_⟩
  intro x m
  rcases mem_insert.mp m with rfl|m
  · exact hw
  exact (mem_singleton.mp m).symm ▸ hv

end DGraph
end Xu
