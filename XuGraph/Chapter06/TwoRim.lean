import XuGraph.Chapter06.ConfigWheel
import XuGraph.Chapter03.RimCheck
import XuGraph.Chapter03.SmallPlanar

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section

namespace TwoRim

abbrev V₂ := Option (Fin 2)
abbrev E₂ := Fin 2 ⊕ Fin 2
abbrev H := (cycleGraph 1).apex
abbrev a : V₂ := some 0
abbrev b : V₂ := some 1
abbrev x : E₂ := .inl 0
abbrev y : E₂ := .inl 1
abbrev i : E₂ := .inr 0
abbrev j : E₂ := .inr 1

def rims : Fin 3 → Rim V₂ E₂ := ![
    ⟨a,[(x,b),(y,a)],i,[(j,i,none)]⟩,
    ⟨a,[(x,b),(j,none),(i,a)],y,[]⟩,
    ⟨a,[(y,b),(j,none),(i,a)],x,[]⟩]

theorem valid : ∀ t, Rim.valid H (rims t) := by
  intro t
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> fin_cases t <;> try decide +kernel
  all_goals rintro (q|q) <;> fin_cases q <;> simp [rims,Rim.sides,x,y,i,j]
theorem separate : ∀ t u, (rims t).edges = (rims u).edges → t = u := by decide +kernel
theorem loopless : H.Loopless := by unfold Loopless Loop;decide +kernel
theorem repeated : H.ends x = H.ends y ∧ x ≠ y := by decide +kernel

theorem external : ∃ T : H.PlaneGraph, ∀ e, e ∈ T.boundary T.exterior ↔ e ∈ (rims 0).edges := by
  have con : (cycleGraph 1).Connected := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact .refl
    · exact Relation.ReflTransGen.single ⟨0,rfl⟩
    · exact Relation.ReflTransGen.single ⟨1,rfl⟩
    exact .refl
  have c := Rim.peripheral H _ (valid 0)
  obtain ⟨R⟩ := planar_small_order (G := H) (by decide)
  obtain ⟨U,k,_⟩ := R.peripheral_face c
  refine ⟨R.turned U,(R.turned U).boundary_exact loopless con.apex_robust c.1 ?_⟩
  intro e m
  obtain ⟨t,u,p⟩ := (k e).mpr m
  exact ⟨t,u,R.turned_boundary U (R.edge_mem e t) p.1,fun g =>
    (R.turned U).exterior.outside (interior_subset g) ((R.turned U).edge_mem e t)⟩

theorem configuration : ∃ R : H.PlaneGraph, R.Configuration ∧ R.faceDegree R.exterior = 2 ∧
    ∀ e, e ∈ R.boundary R.exterior ↔ e = x ∨ e = y := by
  obtain ⟨R,k⟩ := external
  have ct : Fintype.card (Fin 3) = R.faceCount := by
    have h := R.euler (cycleGraph 1).apex_connected
    rw [show H.order = 3 by decide,show H.size = 4 by decide] at h
    rw [Fintype.card_fin];omega
  obtain ⟨g,u,v⟩ := R.face_table rims valid separate ct
  have eq : g 0 = R.exterior := by
    have h : (rims 0).edges = (rims (g.symm R.exterior)).edges := by
      ext e
      rw [← u (g.symm R.exterior),g.apply_symm_apply,k]
    exact (congrArg g (separate _ _ h)).trans (g.apply_symm_apply _)
  refine ⟨R,?_,by rw [← eq,v];rfl,?_⟩
  · intro U t
    obtain ⟨p,rfl⟩ := g.surjective U
    rw [v]
    fin_cases p
    · exact (t eq).elim
    · rfl
    rfl
  intro e
  rw [k]
  exact (show ∀ w, w ∈ (rims 0).edges ↔ w = x ∨ w = y by decide +kernel) e

end TwoRim

end

end Xu.UGraph
