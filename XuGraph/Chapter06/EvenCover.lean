import XuGraph.Chapter06.FlowArithmetic
import XuGraph.Chapter06.UnitCircuits
import XuGraph.Chapter06.TaitCubic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

open scoped symmDiff
variable [Fintype E] [DecidableEq V]

namespace DGraph

theorem KFlow.two_support (h : D.KFlow 2 f) :
    D.underlying.EvenOn (univ.filter fun i => f i ≠ 0) := by
  have r : (univ.filter fun i => f i ≠ 0) = (univ.filter fun i => Odd (f i)) := by
    ext i
    have t := abs_lt.mp (h.2 i)
    simp only [mem_filter,mem_univ,true_and,Int.odd_iff]
    omega
  rw [r]
  exact h.1.odd

theorem NZFlow.halve [Fintype V] (h : D.NZFlow 4 f) :
    ∃ p q, D.KFlow 2 p ∧ (∀ i, p i ≠ 0 ↔ Odd (f i)) ∧ D.KFlow 3 q ∧
      (∀ i, 2 * q i = f i + p i) ∧ ∀ i, Odd (f i) ∨ Odd (q i) := by
  obtain ⟨p,v,t⟩ := even_supported (D := D) h.1.1.odd
  simp only [mem_filter,mem_univ,true_and] at t
  have d (i) : (2 : ℤ) ∣ f i + p i := by
    have a := abs_lt.mp (v.2 i)
    have m := t i
    rw [Int.odd_iff] at m
    omega
  obtain ⟨q,w,r⟩ := (h.1.1.add v.1).quotient (by decide : (2 : ℤ) ≠ 0) d
  refine ⟨p,q,v,t,⟨w,fun i => ?_⟩,r,fun i => ?_⟩
  · have a := abs_lt.mp (v.2 i)
    have b := abs_lt.mp (h.1.2 i)
    have := r i
    rw [abs_lt]
    omega
  have a := h.2 i
  have b := abs_lt.mp (h.1.2 i)
  have := r i
  have m := t i
  simp only [Int.odd_iff] at m ⊢
  omega

end DGraph

namespace UGraph

variable [DecidableEq E]

def TwoEven (G : UGraph V E) [DecidableEq V] [DecidableEq E] :=
  ∃ A B : Finset E, G.EvenOn A ∧ G.EvenOn B ∧ A ∪ B = univ

def ThreeEven (G : UGraph V E) [DecidableEq V] [DecidableEq E] :=
  ∃ A B C : Finset E, G.EvenOn A ∧ G.EvenOn B ∧ G.EvenOn C ∧ A ∪ B ∪ C = univ ∧
    A ∩ B ∩ C = ∅

theorem two_even_three : G.TwoEven ↔ G.ThreeEven := by
  constructor
  · rintro ⟨A,B,u,v,m⟩
    refine ⟨A,B,A ∆ B,u,v,G.evenOn_closed u v,by rw [m];ext;simp,?_⟩
    ext e
    rw [mem_inter,mem_inter,mem_symmDiff]
    exact iff_of_false (by tauto) (notMem_empty _)
  rintro ⟨A,B,C,u,v,w,m,n⟩
  refine ⟨A ∆ C,B ∆ C,G.evenOn_closed u w,G.evenOn_closed v w,?_⟩
  ext i
  have r : i ∈ A ∪ B ∪ C := m.symm ▸ mem_univ i
  have s : i ∉ A ∩ B ∩ C := by rw [n];simp
  simp only [mem_union,mem_inter,mem_symmDiff,mem_univ] at r s ⊢
  tauto

variable [Fintype V]

theorem four_two_even : G.HasNZFlow 4 ↔ G.TwoEven := by
  constructor
  · rintro ⟨D,rfl,f,h⟩
    obtain ⟨p,q,_,_,r,_,s⟩ := DGraph.NZFlow.halve h
    refine ⟨_,_,h.1.1.odd,r.1.odd,?_⟩
    ext i
    simpa only [mem_union,mem_filter,mem_univ,true_and,iff_true] using s i
  rintro ⟨A,B,u,v,m⟩
  obtain ⟨D,rfl⟩ : ∃ D, G.IsOrientation D := ⟨_,G.orient_valid (fun _ => false)⟩
  obtain ⟨p,c,t⟩ := DGraph.even_supported (D := D) u
  obtain ⟨q,d,l⟩ := DGraph.even_supported (D := D) v
  refine ⟨D,rfl,_,c.combine_nz d (by decide) (fun i => ?_)⟩
  rw [t,l,← mem_union,m]
  exact mem_univ i

theorem four_three_even : G.HasNZFlow 4 ↔ G.ThreeEven := four_two_even.trans two_even_three

omit [DecidableEq E] in
theorem Cubic.four_flow (h : G.Cubic) (l : G.Loopless) :
    G.HasNZFlow 4 ↔ G.chiEdge = 3 := by
  rw [four_two_even,Tait.edge_three l h,Tait.cubic_cover l h]
  rfl

end UGraph

end
end Xu
