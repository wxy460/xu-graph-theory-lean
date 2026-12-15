import XuGraph.Chapter07.CubePortConnected

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

variable {R : Finset (Fin n)}

def circulant (h : 0 ∉ R) (p : R.Nonempty) :
    Model (Circulant.undirected R h).Adj (Z n) where
  steps := ⟨↑(addSteps (Circulant.steps R)),by
    obtain ⟨x,hx⟩ := p
    exact ⟨ofAdd x,mem_add.mpr (by simp [Circulant.steps,hx])⟩,steps_exclude h⟩
  label := ofAdd
  step i j := by rw [Circulant.graph_arcs h,cyclic_arc,Cayley.arc]; rfl

def withRing (R : Finset (Fin n)) (h : 0 ∉ R) :=
  linked (fun _ => Equiv.refl _) (Circulant.undirected R h)

theorem withRing_adj (h : 0 ∉ R) (v w : Word n) (i j : Fin n) :
    (withRing R h).Adj (v,i) (w,j) ↔
      (v = w ∧ (j-i ∈ R ∨ i-j ∈ R)) ∨ (i = j ∧ flip i v = w) := by
  rw [withRing,same_order,Circulant.adj]; rfl

def cyclicSteps (R : Finset (Fin n)) :=
  steps (shifts (ofAdd.symm : Z n ≃ Fin n)) (axis 0) (addSteps (Circulant.steps R))

theorem cyclicClosed (R : Finset (Fin n)) : invSet (cyclicSteps R) = cyclicSteps R :=
  symmetric ofAdd.symm (steps_sym R)

theorem cyclicGenerates (h : 0 ∉ R) (p : R.Nonempty)
    (c : (Circulant.undirected R h).Connected) : Generates (cyclicSteps R) :=
  generators ofAdd.symm (((circulant h p).connected_iff _ rfl).mp c)

theorem example747 (h : 0 ∉ R) (p : R.Nonempty)
    (c : (Circulant.undirected R h).Connected) :
    HasModel (withRing R h).Adj ∧ Generates (cyclicSteps R) ∧
      invSet (cyclicSteps R) = cyclicSteps R ∧ (withRing R h).Connected :=
  ⟨expansion_is_cayley (circulant h p) ofAdd.symm,cyclicGenerates h p c,
    cyclicClosed R,linked_connected _ c⟩

def CCC (m : ℕ) := linked (fun _ => Equiv.refl _) (UGraph.cycleGraph (m+2))

theorem problem747a (m : ℕ) : HasModel (CCC m).Adj :=
  expansion_is_cayley (both m) ofAdd.symm

theorem ccc_adj (m : ℕ) (v w : Word (m+3)) (i j : Fin (m+3)) :
    (CCC m).Adj (v,i) (w,j) ↔
      (v = w ∧ (j = i+1 ∨ i = j+1)) ∨ (i = j ∧ flip i v = w) := by
  rw [CCC,same_order,← Circulant.unit_adj, Circulant.adj]
  simp only [mem_singleton,sub_eq_iff_eq_add',Equiv.refl_apply]

theorem ccc_facts (m : ℕ) : (CCC m).Simple ∧ (CCC m).Connected ∧
    (CCC m).Regular 3 ∧ (CCC m).order = 2^(m+3)*(m+3) := by
  refine ⟨Replacement.simple _ _ (UGraph.asGraph_simple _).1 (UGraph.Wheel.simple_rim m),
    linked_connected _ ((UGraph.euler_iff _).mp (UGraph.cycle_euler _)).1,
    Replacement.product_regular _ _ (UGraph.cycle_regular _),?_⟩
  simp [UGraph.order]

end Network

end CubeRoutes

end
end Xu
