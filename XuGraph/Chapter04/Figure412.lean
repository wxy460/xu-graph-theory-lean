import XuGraph.Chapter04.SharpConnectivity
import Mathlib.Data.Fin.VecNotation

namespace Xu.Figure412
open Parameters
open scoped Classical

def left : Fin 3 → Fin 5 := ![0,0,1]
def right : Fin 3 → Fin 5 := ![0,1,1]

def links : Links 4 4 := fun x y => ∃ i, left i = x ∧ right i = y

noncomputable def G := links.graph

theorem count : (G.cutFin (Links.A 4 4)).card = 3 := by
  apply links.count_across left right _ (fun _ _ => Iff.rfl)
  decide

theorem values : G.Simple ∧ G.order = 10 ∧ G.vertexConnectivity = 2 ∧
    G.edgeConnectivity = 3 ∧ G.minDegree = 4 := by
  have m : links.Limited 2 := by
    rintro x y ⟨i,rfl,rfl⟩
    fin_cases i <;> decide
  refine ⟨links.simple,links.order,le_antisymm (links.upper (by decide) m)
    (links.lower (by decide) ?_),links.across_min (by decide) (by decide) count,
    links.minimum (by decide) m (fun _ => Nat.le_add_left _ _)⟩
  intro S h _ _ _ _
  obtain ⟨i,j,w,y⟩ := spare h
  let u : Fin 5 := ⟨i,by omega⟩
  refine ⟨u,u,fun a => w (Finset.mem_image.mpr ⟨u,Finset.mem_toLeft.mpr a,rfl⟩),
    fun a => y (Finset.mem_image.mpr ⟨u,Finset.mem_toRight.mpr a,rfl⟩),?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with t|t
  · exact ⟨0,Fin.ext t.symm,Fin.ext t.symm⟩
  exact ⟨2,Fin.ext t.symm,Fin.ext t.symm⟩

def arcs := (List.finRange 3).map (fun i => ((left i).val,(right i).val + 5))

theorem arcs_iff (x y : Fin 5) : (x.val,y.val+5) ∈ arcs ↔ G.Adj (.inl x) (.inr y) := by
  rw [G,links.adjacent]
  change _ ↔ links x y
  simp only [arcs,List.mem_map,List.mem_finRange,true_and,Prod.mk.injEq,Nat.add_left_inj,links,Fin.ext_iff]

end Xu.Figure412
