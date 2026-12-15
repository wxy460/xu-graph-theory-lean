import XuGraph.Chapter03.TriangularFaces
import XuGraph.Chapter03.GeometricDual
import XuGraph.Chapter05.Independent

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}

structure RimThree (G : UGraph V E) (C : Set E) (x y z : V) (e f g : E) : Prop where
  xy : G.ends e = s(x,y)
  yz : G.ends f = s(y,z)
  zx : G.ends g = s(z,x)
  rim : C = {e,f,g}

namespace RimThree

theorem rot (h : RimThree G C x y z e f g) : RimThree G C y z x f g e := by
  refine ⟨h.yz,h.zx,h.xy,?_⟩
  rw [h.rim]
  ext
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem flip (h : RimThree G C x y z e f g) : RimThree G C y x z e g f := by
  refine ⟨h.xy.trans (Sym2.eq_swap ..),h.zx.trans (Sym2.eq_swap ..),h.yz.trans (Sym2.eq_swap ..),?_⟩
  rw [h.rim]
  ext
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem align (h : RimThree G C x y z e f g) (q : G.ends e = s(u,v)) :
    ∃ t i j, RimThree G C u v t e i j := by
  rcases Sym2.eq_iff.mp (h.xy.symm.trans q) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,h⟩
  exact ⟨_,_,_,h.flip⟩

theorem through (h : RimThree G C x y z e f g) (m : r ∈ C) (q : G.ends r = s(u,v)) :
    ∃ t i j, RimThree G C u v t r i j := by
  rw [h.rim,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl
  · exact h.align q
  · exact h.rot.align q
  exact h.rot.rot.align q

theorem common (h : RimThree G C x y z e f g) : G.Adj x z ∧ G.Adj y z :=
  ⟨G.adj_symm ⟨_,h.zx⟩,⟨_,h.yz⟩⟩

theorem unique {D : Set E} {i j : E} (h : RimThree G C x y z e f g)
    (d : RimThree G D x y z e i j) (s : G.Simple) : C = D := by
  rw [h.rim,d.rim,s.2 (h.yz.trans d.yz.symm),s.2 (h.zx.trans d.zx.symm)]

theorem not_bridge (h : RimThree G C x y z e f g) (s : G.Simple) : ¬G.Bridge e :=
  triangle_not_bridge h.xy (Loopless.ne s.1 h.common.1) (Loopless.ne s.1 h.common.2)
    h.common.1 h.common.2

theorem of_three (p : G.Walk x x) (h : p.length = 3) (m : ∀ i, i ∈ C ↔ i ∈ p.edges) :
    ∃ y z e f g, RimThree G C x y z e f g := by
  cases p with
  | nil => contradiction
  | @cons _ y _ e he q =>
    have h₂ : q.length = 2 := Nat.succ.inj h
    cases q with
    | nil => contradiction
    | @cons _ z _ f hf q =>
      have h₁ : q.length = 1 := Nat.succ.inj h₂
      cases q with
      | nil => contradiction
      | @cons _ w _ g hg q =>
        have h₀ : q.length = 0 := Nat.succ.inj h₁
        cases q with
        | nil =>
          refine ⟨y,z,e,f,g,he,hf,hg,?_⟩
          ext i
          simpa [Chain.edges] using m i
        | cons => contradiction

end RimThree

namespace Representation
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

theorem three_rim (h : 2 ≤ R.faceCount) (s : G.Simple) {U : R.Face}
    (d : R.faceDegree U = 3) (m : e ∈ R.boundary U) (q : G.ends e = s(x,y)) :
    ∃ t i j, RimThree G (R.boundary U) x y t e i j := by
  obtain ⟨C,b,w,p,a,l⟩ := R.boundary_cycle h U
  have low := G.simple_cycle_lower s p a
  have sub : p.edges.toFinset ⊆ (R.boundary U).toFinset :=
    fun _ z => b ((l _).mpr (List.mem_toFinset.mp z))
  have u := R.boundary_le U
  have n : p.length = p.edges.toFinset.card := (List.toFinset_card_of_nodup a.2.2).symm
  have z := Finset.card_le_card sub
  rw [← Set.ncard_eq_toFinset_card'] at z
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [← Set.ncard_eq_toFinset_card']; omega)
  have i : ∀ i, i ∈ R.boundary U ↔ i ∈ p.edges := by
    intro i
    rw [← Set.mem_toFinset,← eq,List.mem_toFinset]
  obtain ⟨_,_,_,_,_,r⟩ := RimThree.of_three p (by omega) i
  exact r.through m q

end Representation

end Xu.UGraph
