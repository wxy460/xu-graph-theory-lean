import XuGraph.Chapter06.Tait
import XuGraph.Chapter03.HamiltonCuts
import XuGraph.Chapter06.CriticalCycles

namespace Xu.UGraph
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

open Finset

theorem two_cut (G : UGraph V E) [Fintype E] : G.Colorable 2 ↔ G.CutEdges univ := by
  constructor
  · rintro ⟨c,p⟩
    refine ⟨{v | c v = 0},fun e => ?_⟩
    obtain ⟨⟨a,b⟩,u⟩ := Sym2.mk_surjective (G.ends e)
    have n := p a b ⟨e,u.symm⟩
    rw [G.sides u.symm]
    simp only [mem_univ,Set.mem_setOf_eq,true_iff]
    omega
  rintro ⟨S,h⟩
  refine ⟨fun x => if x ∈ S then 0 else 1,?_⟩
  rintro x y ⟨e,t⟩
  have r := (G.sides t).mp ((h e).mp (mem_univ _))
  dsimp only
  split_ifs <;> first | decide | tauto

theorem Representation.face_two [Fintype V] [Fintype E] [DecidableEq V] (R : G.PlaneGraph) :
    (∀ e, ¬G.Bridge e) ∧ R.faceChi ≤ 2 ↔ G.EvenGraph := by
  letI := R.faces_finite
  have c (b : ∀ e, ¬G.Bridge e) : R.faceChi ≤ 2 ↔ G.EvenGraph := by
    have l : R.dual.Loopless := fun e t => b e ((R.dual_loop e).mp t)
    rw [R.bridgeless_chi b,l.chi_le,two_cut,← R.dual_even_cut]
    rfl
  exact ⟨fun h => (c h.1).mp h.2,fun h =>
    ⟨G.even_no_bridge h,(c (G.even_no_bridge h)).mpr h⟩⟩

variable [Fintype V] [Fintype E] [DecidableEq E] {C : Finset E}

theorem HamiltonEdges.dual_forest (c : G.HamiltonEdges C) (R : G.PlaneGraph) :
    (R.dual.onEdges Cᶜ).Forest := by
  apply R.dual.forest_no_cycle.mpr
  intro B s h
  obtain ⟨⟨⟨S,u⟩,n⟩,_⟩ := (R.bond_cycle B).mpr h
  have z := (c.cross S u n).1
  rw [sum_eq_zero (fun e he => by simp [useEdge,mem_compl.mp (s he)])] at z
  exact lt_irrefl _ z

theorem HamiltonEdges.four (c : G.HamiltonEdges C) (R : G.PlaneGraph) : R.faceChi ≤ 4 := by
  letI := R.faces_finite
  obtain ⟨g,p⟩ := (c.dual_forest R).two_colors
  have h : R.dual.Colorable 4 := by
    refine (Tait.four_cuts R.dual).mpr
      ⟨C,R.dual.cutFin {v | g v = 0},(R.cycle_dual_cut c.1).1,
        ⟨_,fun _ => R.dual.mem_cutFin⟩,eq_univ_iff_forall.mpr fun e => ?_⟩
    rw [mem_union,R.dual.mem_cutFin]
    by_cases m : e ∈ C
    · exact Or.inl m
    obtain ⟨⟨a,b⟩,u⟩ := Sym2.mk_surjective (R.dual.ends e)
    have n := p a b ⟨⟨e,mem_compl.mpr m⟩,u.symm⟩
    rw [R.dual.sides u.symm]
    simp only [Set.mem_setOf_eq]
    omega
  exact R.face_le.mpr (R.face_colorable.mpr
    (h.pull id (fun _ _ a => ((simpleCore_adj _ _ _).mp a).1)))

omit [DecidableEq E] in
theorem Hamiltonian.face_four (h : G.Hamiltonian) (R : G.PlaneGraph) : R.faceChi ≤ 4 := by
  obtain ⟨_,c⟩ := hamilton_edges_iff.mp h
  exact c.four R

end

end Xu.UGraph
