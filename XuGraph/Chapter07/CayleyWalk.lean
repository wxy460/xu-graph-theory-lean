import XuGraph.Chapter07.CayleyArcs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Submonoid.Membership

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

def leftDigraph (S : Finset Γ) : DGraph Γ (Γ × S) :=
  ⟨inferInstance,fun e => (e.1,e.2.val⁻¹ * e.1)⟩

theorem left_arc (S : Finset Γ) (x y : Γ) :
    (leftDigraph S).Arc x y ↔ x * y⁻¹ ∈ S := by
  constructor
  · rintro ⟨⟨a,s⟩,i⟩
    change (a,s.val⁻¹ * a) = (x,y) at i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj i
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_left];exact s.property
  intro i
  refine ⟨(x,⟨_,i⟩),Prod.ext rfl ?_⟩
  change (x*y⁻¹)⁻¹*x = y
  simp

theorem left_iso (S : Finset Γ) : (digraph S).Isomorphic (leftDigraph S) := by
  have r : Function.Injective (leftDigraph S).ends := by
    rintro ⟨u,a⟩ ⟨v,b⟩ e
    change (u,a.val⁻¹ * u) = (v,b.val⁻¹ * v) at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact Prod.ext rfl (Subtype.ext (inv_injective (mul_right_cancel h)))
  refine (DGraph.iso_iff (no_parallel _) r).mpr ⟨Equiv.inv _,fun x y => ?_⟩
  rw [arc,left_arc]
  change _ ↔ x⁻¹ * (y⁻¹)⁻¹ ∈ S
  rw [inv_inv]

def labels (p : (digraph S).DirectedWalk x y) := p.edges.map (fun e => e.2.val)

theorem labels_mem (p : (digraph S).DirectedWalk x y) : ∀ a ∈ labels p, a ∈ S := by
  intro a i
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp i
  exact e.2.property

theorem factors (p : (digraph S).DirectedWalk x y) :
    y = x * (labels p).prod ∧ p.vertices = (labels p).scanl (· * ·) x ∧
    p.length = (labels p).length := by
  induction p with
  | nil => simp [labels,Chain.edges,Chain.vertices,Chain.length]
  | @cons a b c e i q ih =>
    have h : b = a * e.2.val := by
      change (e.1,e.1*e.2.val) = (a,b) at i
      rw [← (Prod.mk.inj i).1, (Prod.mk.inj i).2]
    change c = a * (e.2.val :: labels q).prod ∧
      a :: q.vertices = (e.2.val :: labels q).scanl (· * ·) a ∧
      q.length + 1 = (e.2.val :: labels q).length
    rw [List.prod_cons,List.scanl_cons,← mul_assoc,← h,← ih.1,← ih.2.1,List.length_cons,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem from_factors (x : Γ) (l : List Γ) (h : ∀ a ∈ l, a ∈ S) :
    ∃ p : (digraph S).DirectedWalk x (x*l.prod), labels p = l := by
  induction l generalizing x with
  | nil => rw [List.prod_nil,mul_one];exact ⟨.nil x,rfl⟩
  | cons a l ih =>
    rw [List.prod_cons,← mul_assoc]
    obtain ⟨p,j⟩ := ih (x*a) (fun b i => h b (List.mem_cons_of_mem _ i))
    exact ⟨.cons (x,⟨a,h a List.mem_cons_self⟩) rfl p,congrArg (a :: ·) j⟩

theorem walk_iff (S : Finset Γ) (x y : Γ) (m : ℕ) :
    (∃ p : (digraph S).DirectedWalk x y, p.length = m) ↔
    ∃ l : List Γ, (∀ a ∈ l, a ∈ S) ∧ l.length = m ∧ y = x*l.prod := by
  constructor
  · rintro ⟨p,i⟩
    exact ⟨_,labels_mem p,(factors p).2.2.symm.trans i,(factors p).1⟩
  rintro ⟨l,h,i,rfl⟩
  obtain ⟨p,r⟩ := from_factors x l h
  exact ⟨p,(factors p).2.2.trans ((congrArg List.length r).trans i)⟩

theorem reaches_iff (S : Finset Γ) (x y : Γ) :
    (digraph S).Reaches x y ↔ x⁻¹*y ∈ Submonoid.closure (S : Set Γ) := by
  change _ ↔ _ ∈ (Submonoid.closure (S : Set Γ) : Set Γ)
  rw [Submonoid.closure_eq_image_prod]
  constructor
  · intro g
    obtain ⟨p,_⟩ := ((digraph S).path_iff_reach x y).mpr g
    exact ⟨_,labels_mem p,(inv_mul_eq_iff_eq_mul.mpr (factors p).1).symm⟩
  rintro ⟨l,h,e⟩
  obtain rfl := inv_mul_eq_iff_eq_mul.mp e.symm
  exact (from_factors x l (S := S) h).choose.reach

def Generates (S : Finset Γ) := Subgroup.closure (S : Set Γ) = ⊤

theorem reachable [Finite Γ] (S : Finset Γ) (x y : Γ) :
    (digraph S).Reaches x y ↔ x⁻¹*y ∈ Subgroup.closure (S : Set Γ) := by
  rw [reaches_iff,← Subgroup.closure_toSubmonoid_of_finite]
  rfl

theorem strong_iff [Finite Γ] (S : Finset Γ) : (digraph S).Strong ↔ Generates S := by
  constructor
  · intro h
    apply top_unique
    intro y _
    simpa using (reachable S 1 y).mp (h 1 y)
  intro h x y
  rw [reachable,show Subgroup.closure (S : Set Γ) = ⊤ from h]
  exact Subgroup.mem_top _

theorem connected_iff [Fintype Γ] (h : 1 ∉ S) : (digraph S).Connected ↔ Generates S :=
  (DGraph.vertex_strong (simple h) (transitive S)).symm.trans (strong_iff S)

end Cayley

end
end Xu
