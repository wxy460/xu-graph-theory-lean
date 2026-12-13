import XuGraph.Chapter07.CayleyColor
import XuGraph.Chapter07.AtomOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

variable [Fintype Γ] {A : Finset Γ}

def byLeft (S : Finset Γ) (g : Γ) : (digraph S).pointGroup :=
  ⟨phi Γ g,translate S g⟩

theorem atom_at_one (a : (digraph S).KAtom A) :
    ∃ B, (digraph S).KAtom B ∧ 1 ∈ B := by
  obtain ⟨x,i⟩ := a.1.nonempty
  refine ⟨A.map (byLeft S x⁻¹).val.toEmbedding,?_,mem_map.mpr ⟨x,i,inv_mul_cancel _⟩⟩
  rw [DGraph.atom_sign] at a ⊢
  exact a.imp (fun t => t.move _) (fun t => t.move _)

theorem stabilizes (a : (digraph S).KAtom A) (i : 1 ∈ A) (j : x ∈ A) :
    A.map (byLeft S x).val.toEmbedding = A := by
  have m : x ∈ A.map (byLeft S x).val.toEmbedding := mem_map.mpr ⟨1,i,mul_one _⟩
  by_contra h
  rcases DGraph.atom_sign.mp a with u|u
  · exact disjoint_left.mp ((u.move _).disjoint u h) m j
  exact disjoint_left.mp ((u.move _).disjoint u h) m j

def subgroup (a : (digraph S).KAtom A) (i : 1 ∈ A) : Subgroup Γ where
  carrier := A
  one_mem' := i
  mul_mem' {x y} h k := by
    change x * y ∈ A
    have t := mem_map_of_mem (byLeft S x).val.toEmbedding (show y ∈ A from k)
    rw [stabilizes a i h] at t
    exact t
  inv_mem' {x} h := by
    have t : 1 ∈ A.map (byLeft S x).val.toEmbedding := by rwa [stabilizes a i h]
    obtain ⟨y,m,v⟩ := mem_map.mp t
    rw [inv_eq_of_mul_eq_one_right (show x * y = 1 from v)]
    exact m

theorem atom_closure (a : (digraph S).KAtom A) (i : 1 ∈ A) :
    Subgroup.closure (↑(S ∩ A) : Set Γ) = subgroup a i := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun _ j => (mem_inter.mp j).2) ?_
  let h : (A : Set Γ).Nonempty := ⟨1,i⟩
  let H := subgroup a i
  let K := Subgroup.closure (↑(S ∩ A) : Set Γ)
  have f (x y : (A : Set Γ)) (q : ((digraph S).induce h).Reaches x y) :
      x.val ∈ K → y.val ∈ K := by
    induction q with
    | refl => exact id
    | @tail u v _ b ih =>
      intro m
      have r := (arc S u.val v.val).mp (((digraph S).induce_arc h u v).mp b)
      have w : u.val⁻¹ * v.val ∈ K := Subgroup.subset_closure
        (show _ ∈ S ∩ A from mem_inter.mpr ⟨r,H.mul_mem (H.inv_mem u.property) v.property⟩)
      simpa only [mul_inv_cancel_left] using K.mul_mem (ih m) w
  exact fun x j => f ⟨1,i⟩ ⟨x,j⟩ (a.induced_strong h _ _) K.one_mem

theorem generators_nonempty (a : (digraph S).KAtom A) (i : 1 ∈ A) (e : 1 ∉ S) :
    (S ∩ A).Nonempty ↔ 2 ≤ A.card := by
  constructor
  · rintro ⟨x,j⟩
    obtain ⟨k,u⟩ := mem_inter.mp j
    exact one_lt_card.mpr ⟨1,i,x,u,fun p => e (p.symm ▸ k)⟩
  intro m
  by_contra r
  have t := atom_closure a i
  rw [not_nonempty_iff_eq_empty.mp r,coe_empty,Subgroup.closure_empty] at t
  obtain ⟨x,j,y,k,d⟩ := one_lt_card.mp m
  have f (z : Γ) (u : z ∈ A) : z = 1 := Subgroup.mem_bot.mp
    (t.symm ▸ (show z ∈ subgroup a i from u))
  exact d ((f x j).trans (f y k).symm)

end Cayley

end
end Xu
