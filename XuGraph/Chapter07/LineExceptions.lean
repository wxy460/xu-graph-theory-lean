import XuGraph.Chapter07.EdgeGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph.StarCases

def three : UGraph (Fin 3) (Fin 3) := ⟨inferInstance,fun i => s(i,i+1)⟩

def fork : UGraph (Fin 4) (Fin 3) := ⟨inferInstance,fun i => s(0,i.succ)⟩

theorem fork_simple : fork.Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

theorem exceptional :
    three.Triangle ∧ fork.Claw ∧ three.EdgeIsomorphic fork ∧ ¬three.Isomorphic fork := by
  refine ⟨⟨?_,rfl⟩,⟨rfl,fork_simple,fun i => if i = 0 then 0 else 1,?_,?_⟩,
    ⟨Equiv.refl _,?_⟩,fun ⟨t⟩ => ?_⟩
  · unfold Complete Simple Loop Function.Injective Adj
    decide +kernel
  · unfold CompleteParts Function.Surjective
    simp only [toSimpleGraph_adj]
    decide +kernel
  · decide +kernel
  · unfold EdgeIso EdgeAdj Inc
    decide +kernel
  have e : 3 = 4 := Fintype.card_congr t.vertex
  contradiction

def four : UGraph (Fin 4) (Bool × Fin 3) :=
  ⟨inferInstance,fun ⟨b,i⟩ => if b then s((i+1).succ,(i+2).succ) else s(0,i.succ)⟩

theorem four_complete : four.Complete := by
  unfold Complete Simple Loop Function.Injective Adj
  decide +kernel

def opposite : Equiv.Perm (Bool × Fin 3) :=
  ⟨fun ⟨b,i⟩ => (!b,i),fun ⟨b,i⟩ => (!b,i),by rintro ⟨_|_,i⟩ <;> rfl,by rintro ⟨_|_,i⟩ <;> rfl⟩

theorem not_induced :
    four.edgeAutomorphism opposite ∧ opposite ∉ edgeGroup four_complete.1 := by
  constructor
  · unfold edgeAutomorphism EdgeIso EdgeAdj Inc
    decide +kernel
  rintro ⟨p,e⟩
  have u (i : Fin 3) : four.Inc (true,i) (p.val 0) := by
    have t := edgeAction_inc four_complete.1 p (false,i) 0
    rw [e] at t
    exact t.mpr (Sym2.mem_mk_left ..)
  exact (by unfold Inc;decide +kernel : ∀ x, ¬∀ i, four.Inc (true,i) x) _ u

theorem opposite_strict : edgeGroup four_complete.1 < relGroup four.line.Adj := by
  refine lt_of_le_of_ne ?_ (fun h => not_induced.2 (h.symm ▸
    (show opposite ∈ relGroup four.line.Adj from not_induced.1)))
  rintro _ ⟨p,rfl⟩
  exact edgeAction_edge four_complete.1 p

end UGraph.StarCases

end
end Xu
