import XuGraph.Chapter04.MatchedCuts
import XuGraph.Chapter04.RealizeParameters

namespace Xu
open Finset Sum
open scoped Classical
noncomputable section

theorem UGraph.matched_degree {V E : Type*} (G : UGraph V E)
    [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple)
    (f : Fin (G.order/2) × Bool ↪ V)
    (h : ∀ i, G.order < G.degree (f (i,true)) + G.degree (f (i,false))) :
    G.edgeConnectivity = G.minDegree := by
  rw [← G.symmetric_edge,← G.symmetric_min]
  apply G.symmetric.matched_degree (G.symmetric_simple s) f
  have eq (x : V) : G.symmetric.lesser x = G.degree x := by
    rw [DGraph.lesser,(G.symmetric_degrees x).1,(G.symmetric_degrees x).2,min_self]
  intro i
  rw [eq,eq]
  exact h i

namespace Parameters
def uneven := (sparse 2 5 1 1).graph

def shared : Fin (9/2) → Sym2 (Points 2 5) :=
  fun i => s(inr (0 : Fin 6),inr (⟨i.val+1,by omega⟩ : Fin 6))

theorem overlap : uneven.Simple ∧ uneven.order = 9 ∧ uneven.minDegree = 2 ∧
    uneven.vertexConnectivity = 1 ∧ uneven.edgeConnectivity = 1 ∧
    Function.Injective shared ∧ ∀ i, ∃ x y, x ≠ y ∧ shared i = s(x,y) ∧
      uneven.order < uneven.degree x + uneven.degree y := by
  have t := sparse_values (k := 1) (l := 1) (d := 2) (b := 5)
    (by decide) (by decide) (by decide) (by omega)
  have o : uneven.order = 9 := Links.order _
  refine ⟨Links.simple _,o,t.1,t.2.1,t.2.2,?_,?_⟩
  · intro i j w
    rw [shared,shared,Sym2.eq_iff] at w
    simp only [inr.injEq,Fin.ext_iff,Fin.val_zero] at w
    exact Fin.ext (by omega)
  intro i
  let v : Fin 6 := ⟨i.val + 1,by omega⟩
  refine ⟨inr 0,inr v,fun e => ?_,rfl,?_⟩
  · have p := congrArg Fin.val (inr.inj e)
    change 0 = i.val + 1 at p
    omega
  rw [o,uneven,Links.right_degree,Links.right_degree]
  omega

end Parameters
end
end Xu
