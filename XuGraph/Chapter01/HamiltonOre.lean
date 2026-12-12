import XuGraph.Chapter01.HamiltonEdge

namespace Xu.Hamilton
open Finset SimpleGraph UGraph
open scoped Classical
variable {V : Type*} [Nonempty V] {G H : SimpleGraph V} {x y : V}

def HasCycle (G : SimpleGraph V) := (asGraph G).Hamiltonian

def MaximalNonHamiltonian (G : SimpleGraph V) :=
  ¬HasCycle G ∧ ∀ x y, x ≠ y → ¬G.Adj x y → HasCycle (G ⊔ edge x y)

theorem maximal_extension (no : ¬HasCycle G) [Fintype V] :
    ∃ H : SimpleGraph V, G ≤ H ∧ MaximalNonHamiltonian H := by
  let S := {H : SimpleGraph V | G ≤ H ∧ ¬HasCycle H}
  obtain ⟨H,⟨le,n⟩,max⟩ := S.toFinite.exists_maximal ⟨G,le_rfl,no⟩
  refine ⟨H,le,n,?_⟩
  intro a b ne missing
  by_contra bad
  have sub : H ⊔ edge a b ≤ H := max ⟨le.trans le_sup_left,bad⟩ le_sup_left
  exact missing (sub ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))))

variable [Fintype V]

theorem mono (n : 3 ≤ Fintype.card V) (le : G ≤ H) (h : HasCycle G) : HasCycle H := by
  refine (asGraph G).transfer_hamilton n ?_ h
  intro a b
  rw [asGraph_adj,asGraph_adj]
  exact fun m => le m

theorem add_edge (n : 3 ≤ Fintype.card V) (h : HasCycle (G ⊔ edge x y)) :
    ((asGraph G).addEdge x y).Hamiltonian := by
  refine (asGraph (G ⊔ edge x y)).transfer_hamilton n ?_ h
  intro a b
  rw [asGraph_adj,sup_adj,edge_adj]
  rintro (adj|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩)
  · obtain ⟨e,m⟩ := (asGraph_adj G _ _).mpr adj
    exact ⟨some e,m⟩
  · exact ⟨none,rfl⟩
  exact ⟨none,Sym2.eq_swap ..⟩

theorem maximal_path (n : 3 ≤ Fintype.card V) (h : MaximalNonHamiltonian G)
    (ne : x ≠ y) (missing : ¬G.Adj x y) : Chain.HamiltonPath (asGraph G).step x y :=
  (asGraph G).cut_added_edge h.1 (add_edge n (h.2 x y ne missing))

theorem insert_iff (n : 3 ≤ Fintype.card V) (high : Fintype.card V ≤ G.degree x + G.degree y) :
    HasCycle (G ⊔ edge x y) ↔ HasCycle G := by
  have bound : (asGraph G).order ≤ (asGraph G).degree x + (asGraph G).degree y := by
    rw [asGraph_degree,asGraph_degree]
    exact high
  exact ⟨fun h => ((asGraph G).add_edge_hamilton_iff (asGraph_simple G) n bound).mp (add_edge n h),
    mono n le_sup_left⟩

theorem maximal_nonedge (n : 3 ≤ Fintype.card V) (h : MaximalNonHamiltonian G)
    (ne : x ≠ y) (missing : ¬G.Adj x y) :
    G.degree x + G.degree y ≤ Fintype.card V - 1 := by
  by_contra bad
  exact h.1 ((insert_iff (G := G) (x := x) (y := y) n (by omega)).mp (h.2 x y ne missing))

theorem complete (n : 3 ≤ Fintype.card V) (full : ∀ x y, x ≠ y → G.Adj x y) : HasCycle G :=
  (asGraph G).complete_hamilton ⟨asGraph_simple G,fun x y ne => (asGraph_adj G x y).mpr
    (full x y ne)⟩ n

end Xu.Hamilton
