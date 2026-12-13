import XuGraph.Chapter07.CayleyWatkins
import XuGraph.Chapter07.CayleyCyclic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph.TwoFours

abbrev Site := Fin 2 × Fin 4
abbrev Link := Fin 2 × Fin 6

def pair : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(2,3),(1,3),(1,2)]

def graph : UGraph Site Link :=
  ⟨inferInstance,fun e => s((e.1,(pair e.2).1),(e.1,(pair e.2).2))⟩

theorem simple : graph.Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

theorem cubic : graph.Cubic := by
  unfold Cubic Regular
  decide +kernel

theorem adj (u v : Site) : graph.Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := by
  revert u v
  unfold Adj
  decide +kernel

theorem not_two : ¬graph.Bipartite := by
  rintro ⟨f,_,h⟩
  have a (i j : Fin 4) (e : i ≠ j) : f (0,i) ≠ f (0,j) := h _ _ ((adj _ _).mpr ⟨rfl,e⟩)
  have t (x y z : Bool) : x ≠ y → y ≠ z → x ≠ z → False := by revert x y z;decide
  exact t _ _ _ (a 0 1 (by decide)) (a 1 2 (by decide)) (a 0 2 (by decide))

theorem disconnected : ¬graph.Connected := by
  intro h
  have a {x y : Site} (t : Relation.ReflTransGen graph.Adj x y) : x.1 = y.1 := by
    induction t with
    | refl => rfl
    | tail _ l ih => exact ih.trans ((adj _ _).mp l).1
  exact (by decide : (0 : Fin 2) ≠ 1) (a (h (0,0) (1,0)))

theorem edge_transitive : graph.EdgeTransitive := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  have diff (k : Fin 6) : (pair k).1 ≠ (pair k).2 := by revert k;decide
  obtain ⟨q,r,s⟩ := pair_perm (diff u) (diff v)
  let p := Equiv.prodCongr (Equiv.swap i j) q
  have a : p ∈ graph.pointGroup := by
    intro x y
    rw [adj,adj]
    simp [p]
  refine ⟨⟨p,a⟩,?_⟩
  change s(p (i,(pair u).1),p (i,(pair u).2)) =
    s((j,(pair v).1),(j,(pair v).2))
  simp [p,r,s]

def steps : Finset Link := {(0,1),(0,2),(0,4),(0,5)}

theorem link_adj (e f : Link) : graph.line.Adj e f ↔ -e+f ∈ steps := by
  revert e f
  decide +kernel

def model : Cayley.Model graph.line.Adj (Multiplicative Link) where
  steps := ⟨↑(Cayley.addSteps steps),
    ⟨Multiplicative.ofAdd (0,1),Cayley.mem_add.mpr (by decide)⟩,
    Cayley.add_identity (by decide)⟩
  label := Multiplicative.ofAdd
  step e f := (link_adj e f).trans Cayley.mem_add.symm

theorem counterexample : graph.order = 8 ∧ graph.Simple ∧ graph.Cubic ∧
    ¬graph.Bipartite ∧ graph.EdgeTransitive ∧ ¬graph.Connected ∧
    PointTransitive graph.line.Adj ∧ Cayley.HasModel graph.line.Adj :=
  ⟨by decide,simple,cubic,not_two,edge_transitive,disconnected,model.transitive,
    ⟨_,_,⟨model⟩⟩⟩

end UGraph.TwoFours

end
end Xu
