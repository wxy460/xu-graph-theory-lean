import XuGraph.Chapter07.ReplacementLocal
import XuGraph.Chapter07.EvenFigure

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

namespace Figure726

open Cayley Cayley.Alternating

abbrev A := Fin 4
abbrev B := Fin 3
abbrev T := A × B

def dest (x : A) (i : B) : A :=
  (([[1,3,2],[0,2,3],[0,1,3],[2,1,0]] : List (List A)).get x).getD i.val 0

def numbering : Labels (clique A) B where
  dest := dest
  separate := by
    change ∀ x i j, dest x i = dest x j → i = j
    decide +kernel
  onto := by
    intro x y
    rw [clique_adj]
    revert x y
    decide +kernel

def ports := numbering.ports (is_clique A).1

def product := graph ports (clique B)

theorem members (x y : A) (i j : B) : product.Adj (x,i) (y,j) ↔
    x = y ∧ i ≠ j ∨ dest x i = y ∧ dest y j = x := by
  rw [product,ports,numbering.adjacency,clique_adj]
  rfl

def labels (p : T) : Fin 12 :=
  (([[4,5,3],[6,7,8],[0,1,2],[10,11,9]] : List (List (Fin 12))).get p.1).getD p.2.val 0

theorem all : Function.Bijective labels := by
  have h : ∀ p q, labels p = labels q → p = q := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ => h _ _,by simp [T,A,B]⟩

def correspondence := (Equiv.ofBijective labels all).trans (Equiv.ofBijective _ Figure721.four)

def AN4 := network (0 : A) 1 2 (by decide) (by decide)

theorem step (p q : T) : product.Adj p q ↔ AN4.Adj (correspondence p) (correspondence q) := by
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := q
  rw [members,AN4,network,undirected,UGraph.asGraph_adj]
  change _ ↔ (digraph _).Arc (Figure721.name (labels (x,i))) (Figure721.name (labels (y,j)))
  rw [Figure721.check_an]
  revert x i y j
  decide +kernel

theorem isomorphic : product.Isomorphic AN4 :=
  (UGraph.iso_iff (G := product) (H := AN4)
    (simple ports _ (is_clique A).1.1 (is_clique B).1).2
    (UGraph.asGraph_simple _).2).mpr ⟨correspondence,step⟩

theorem parameters : product.order = 12 ∧ product.size = 18 ∧ product.Regular 3 := by
  refine ⟨by simp [UGraph.order,A,B],?_,?_⟩
  · rw [product,size]
    have l : (clique A).size = 6 := by
      have h : (clique A).Regular 3 := (clique A).complete_degree (is_clique A)
      have t := (clique A).regular_count h
      change 4 * 3 = 2 * (clique A).size at t
      omega
    have r : (clique B).size = 3 := by
      have h : (clique B).Regular 2 := (clique B).complete_degree (is_clique B)
      have t := (clique B).regular_count h
      change 3 * 2 = 2 * (clique B).size at t
      omega
    rw [l,r]
    rfl
  exact product_regular ports _ ((clique B).complete_degree (is_clique B))

theorem triangle : (clique B).Triangle := ⟨is_clique B,rfl⟩

def bridge (p : T) : T :=
  (dest p.1 p.2,((List.finRange 3).find? (fun j => dest (dest p.1 p.2) j = p.1)).getD 0)

theorem bridge_eq (p : T) : next ports p = bridge p := by
  obtain ⟨x,i⟩ := p
  change next (numbering.ports _) (x,i) = (_, _)
  rw [numbering.next_iff]
  change dest x i = dest x i ∧ dest _ _ = x
  revert x i
  decide +kernel

theorem cross_table (p : T) : labels (bridge p) = Figure721.next (labels p) 2 := by
  revert p
  decide +kernel

theorem local_table (p : T) (j : B) :
    j ≠ p.2 ↔ labels (p.1,j) = Figure721.next (labels p) 0 ∨
      labels (p.1,j) = Figure721.next (labels p) 1 := by
  revert p j
  decide +kernel

end Figure726

end Replacement

end
end Xu
