import XuGraph.Chapter05.IndependentValues
import XuGraph.Chapter04.SeparatedSides

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {I S : Set V} {x y : V} {A B : Finset V}

def neighborsAt (G : UGraph V E) (x : V) := {y | G.Adj x y}

namespace BondyCut

def rest (A B : Finset V) := ((A : Set V) ∪ (B : Set V))ᶜ

theorem turn (g : Chain.Gap G.step A B) : Chain.Gap G.step B A :=
  ⟨g.right,g.left,g.disjoint.symm,fun _ i _ j h => g.missing _ j _ i (G.adj_symm h)⟩

theorem diff (g : Chain.Gap G.step A B) (a : x ∈ A) (b : y ∈ B) : x ≠ y :=
  fun e => Finset.disjoint_left.mp g.disjoint (e ▸ a) b

theorem inside (g : Chain.Gap G.step A B) (a : x ∈ A) (b : y ∈ B) :
    G.neighborsAt x ∩ G.neighborsAt y ⊆ rest A B :=
  fun _ h k => k.elim (fun p => g.missing _ p _ b (G.adj_symm h.2)) (fun p => g.missing _ a _ p h.1)

variable [Finite V]

theorem rest_size (d : Disjoint A B) :
    A.card + B.card + (rest A B).ncard = Nat.card V := by
  have r : Disjoint (A : Set V) (B : Set V) := Finset.disjoint_coe.mpr d
  have k := ncard_le_card ((A : Set V) ∪ (B : Set V))
  rw [ncard_union_eq r,ncard_coe_finset,ncard_coe_finset] at k
  rw [rest,ncard_compl,ncard_union_eq r,ncard_coe_finset,ncard_coe_finset,Nat.add_sub_of_le k]

theorem union_indep (m : G.Independent I) (i : x ∈ I) (j : y ∈ I) :
    (G.neighborsAt x ∪ G.neighborsAt y).ncard ≤ Nat.card V - I.ncard := by
  rw [← ncard_compl]
  exact ncard_le_ncard fun z u k => u.elim (m.onSet x i z k) (m.onSet y j z k)

theorem union_opposite (m : G.Independent I) (i : x ∈ I) (g : Chain.Gap G.step A B)
    (a : x ∈ A) (b : y ∈ B) (d : ∀ z ∈ B, z ∉ I) :
    (G.neighborsAt x ∪ G.neighborsAt y).ncard + I.ncard + 1 ≤
      Nat.card V + (I ∩ rest A B).ncard := by
  have u : Disjoint (G.neighborsAt x ∪ G.neighborsAt y) (insert y (I \ rest A B)) := by
    rw [disjoint_left]
    rintro z h (rfl|⟨t,n⟩)
    · exact h.elim (g.missing _ a _ b) (fun k => m.1.ne k rfl)
    have q : z ∈ A := (show z ∈ (A : Set V) ∪ (B : Set V) from not_not.mp n).resolve_right
      (fun w => d _ w t)
    exact h.elim (m.onSet _ i _ t) (fun k => g.missing _ q _ b (G.adj_symm k))
  have w := ncard_le_card ((G.neighborsAt x ∪ G.neighborsAt y) ∪ insert y (I \ rest A B))
  rw [ncard_union_eq u,ncard_insert_of_notMem (fun v => d _ b v.1)] at w
  have h := ncard_inter_add_ncard_diff_eq_ncard I (rest A B)
  omega

theorem common (m : G.Independent I) (i : x ∈ I) (g : Chain.Gap G.step A B)
    (a : x ∈ A) (b : y ∈ B) :
    (G.neighborsAt x ∩ G.neighborsAt y).ncard ≤ (rest A B).ncard - (I ∩ rest A B).ncard := by
  rw [← ncard_diff (show I ∩ rest A B ⊆ rest A B from inter_subset_right)]
  exact ncard_le_ncard fun v h => ⟨inside g a b h,fun r => m.onSet _ i _ r.1 h.1⟩

end BondyCut
end
end Xu.UGraph
