import XuGraph.Chapter07.AtomOrbits
import XuGraph.Chapter01.Induced

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace OneSided

def except (n : ℕ) : Finset (Fin (n+4)) := {1,2}

def relation (n : ℕ) : LooplessRel (Fin (n+4)) :=
  ⟨fun x y => x ≠ y ∧ ¬(x = 0 ∧ y ∈ except n), fun _ p => p.1 rfl⟩

abbrev graph (n : ℕ) := (relation n).digraph

theorem arc {i j : Fin (n+4)} :
    (graph n).Arc i j ↔ i ≠ j ∧ ¬(i = 0 ∧ j ∈ except n) :=
  (relation n).digraph_arc i j

theorem size (n : ℕ) : (except n).card = 2 := by
  rw [except,card_pair (show (1 : Fin (n+4)) ≠ 2 by
    intro e
    have t := congrArg Fin.val e
    change 1 % (n+4) = 2 % (n+4) at t
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at t
    omega)]

theorem gap (n : ℕ) : Chain.Gap (graph n).step {0} (except n) := by
  have z : (0 : Fin (n+4)) ∉ except n := by
    simp only [except,mem_insert,mem_singleton]
    rintro (e | e) <;> have t := congrArg Fin.val e
    · change 0 = 1 % (n+4) at t
      rw [Nat.mod_eq_of_lt (by omega)] at t
      omega
    change 0 = 2 % (n+4) at t
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  refine ⟨singleton_nonempty _,card_pos.mp (by rw [size];decide),disjoint_singleton_left.mpr z,?_⟩
  intro x i y j h
  exact (arc.mp h).2 ⟨mem_singleton.mp i,j⟩

variable {A B : Finset (Fin (n+4))}

theorem classify (g : Chain.Gap (graph n).step A B) : A = {0} ∧ B ⊆ except n := by
  have t (i) (a : i ∈ A) (j) (b : j ∈ B) : i = 0 ∧ j ∈ except n := by
    by_contra h
    exact g.missing i a j b (arc.mpr ⟨fun e => disjoint_left.mp g.disjoint (e ▸ a) b,h⟩)
  obtain ⟨x,i⟩ := g.left
  obtain ⟨y,j⟩ := g.right
  exact ⟨Subset.antisymm (fun u a => mem_singleton.mpr (t u a y j).1)
    (singleton_subset_iff.mpr ((t x i y j).1 ▸ i)),fun v b => (t x i v b).2⟩

theorem kappa (n : ℕ) : (graph n).vertexConnectivity = n + 1 := by
  have l := (gap n).bound
  rw [card_singleton,size,Fintype.card_fin] at l
  refine le_antisymm (by unfold DGraph.vertexConnectivity;omega) ?_
  apply (Chain.gap_criterion (by rw [Fintype.card_fin];omega)).mpr
  intro A B g
  obtain ⟨rfl,h⟩ := classify g
  have v := card_le_card h
  rw [size] at v
  rw [card_singleton,Fintype.card_fin]
  omega

theorem strong (n : ℕ) : (graph n).Strong :=
  (graph n).k_strong (k := n+1) (kappa n).ge (by omega)

theorem sides (n : ℕ) : (graph n).KSides {0} (except n) :=
  ⟨gap n,strong n,by rw [kappa,card_singleton,size,DGraph.order,Fintype.card_fin];omega⟩

theorem atomic (n : ℕ) : (graph n).atomicNumber = 1 := by
  have u := (sides n).left_bound
  obtain ⟨A,h⟩ := DGraph.Fragment.has_atom (D := graph n) (A := {0}) (.inl ⟨_,sides n⟩)
  exact le_antisymm (u.trans_eq (card_singleton _)) (DGraph.atom_pos h)

theorem positive (n : ℕ) : (graph n).PositiveAtom {0} :=
  ⟨⟨_,sides n⟩,(card_singleton _).trans (atomic n).symm⟩

theorem unique (a : (graph n).PositiveAtom A) : A = {0} :=
  (classify a.1.choose_spec.toGap).1

theorem no_negative (n : ℕ) (B : Finset (Fin (n+4))) : ¬ (graph n).NegativeAtom B := by
  rintro ⟨⟨A,g⟩,l⟩
  have t := g.size
  rw [(classify g.toGap).1,card_singleton,kappa,l,atomic,DGraph.order,Fintype.card_fin] at t
  omega

theorem opposite (n : ℕ) :
    (graph n).reverse.NegativeAtom {0} ∧ ∀ B, ¬(graph n).reverse.PositiveAtom B :=
  ⟨(DGraph.reverse_atom (D := (graph n).reverse)).mp (positive n),fun B h =>
    no_negative n B (DGraph.reverse_atom.mp h)⟩

end OneSided

end
end Xu
