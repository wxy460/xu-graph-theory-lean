import XuGraph.Chapter07.AtomIntersection
import XuGraph.Chapter07.PrintedFragments

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
variable [Fintype V] {A B S : Finset V}

def Fragment (G : UGraph V E) [Fintype V] (A : Finset V) := G.symmetric.Fragment A
def KAtom (G : UGraph V E) [Fintype V] (A : Finset V) := G.symmetric.KAtom A
def atomicNumber (G : UGraph V E) [Fintype V] := G.symmetric.atomicNumber

theorem swap_sides (g : G.symmetric.KSides A B) : G.symmetric.KSides B A := by
  refine ⟨⟨g.right,g.left,g.disjoint.symm,?_⟩,g.strong,by rw [add_comm B.card];exact g.size⟩
  intro y j x i n
  exact g.missing x i y j (G.paired_arc.mpr (G.adj_symm (G.paired_arc.mp n)))

theorem fragment_positive : G.Fragment A ↔ G.symmetric.PositiveFragment A := by
  refine ⟨fun h => ?_,fun h => Or.inl h⟩
  rcases h with a|⟨B,g⟩
  · exact a
  exact ⟨B,swap_sides g⟩

theorem atom_positive : G.KAtom A ↔ G.symmetric.PositiveAtom A :=
  and_congr_left' fragment_positive

theorem atom_separator : G.KSeparator S ↔ G.symmetric.KSeparator S := by
  rw [DGraph.KSeparator,paired_separating,symmetric_vertex,KSeparator,Separating,and_assoc]

theorem KAtom.disjoint (a : G.KAtom A) (b : G.KAtom B) (d : A ≠ B) : Disjoint A B :=
  (atom_positive.mp a).disjoint (atom_positive.mp b) d

theorem KAtom.separator (a : G.KAtom A) (s : G.KSeparator S) :
    (A ∩ S).Nonempty ↔ A ⊆ S := by
  obtain ⟨C,T,h,l⟩ := (atom_separator.mp s).sides
  have b := atom_positive.mp a
  refine ⟨?_,fun u => a.1.nonempty.mono (subset_inter_iff.mpr ⟨Subset.rfl,u⟩)⟩
  rintro ⟨x,i⟩ y j
  obtain ⟨u,v⟩ := mem_inter.mp i
  by_contra k
  have n : y ∈ C ∪ T := l.symm ▸ mem_compl.mpr k
  have m : x ∈ C ∪ T := by
    rcases mem_union.mp n with r|r
    · exact mem_union.mpr (.inl (((b.meet ⟨T,h⟩).mp ⟨y,mem_inter.mpr ⟨j,r⟩⟩) u))
    exact mem_union.mpr (.inr (((b.meet ⟨C,swap_sides h⟩).mp ⟨y,mem_inter.mpr ⟨j,r⟩⟩) u))
  rw [l,mem_compl] at m
  exact m v

theorem KAtom.contacts (a : G.KAtom A) (b : G.KAtom B)
    (i : x ∈ A) (j : y ∈ B) (m : G.Adj x y) (d : A ≠ B) :
    B ⊆ G.symmetric.fringe A := by
  have s := atom_separator.mpr (atom_positive.mp a).1.choose_spec.separator
  exact (b.separator s).mp ⟨y,mem_inter.mpr ⟨j,DGraph.mem_fringe.mpr
    ⟨fun t => disjoint_left.mp (a.disjoint b d) t j,x,i,G.paired_arc.mpr m⟩⟩⟩

end UGraph

end
end Xu
