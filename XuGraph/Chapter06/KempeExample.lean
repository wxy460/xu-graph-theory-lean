import XuGraph.Chapter06.FiveColor
import XuGraph.Chapter03.GridDrawing

namespace Xu.Kempe
open UGraph

def edges (e : Fin 19) : Fin 10 × Fin 10 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,4),(4,5),(5,3),(3,1),
    (1,6),(6,7),(7,4),(2,8),(8,9),(1,8),(6,8),(7,9),(4,9)] e

def points (i : Fin 10) : Grid.Point :=
  ![(150,185),(56,144),(150,108),(90,260),(244,144),(208,260),
    (38,30),(262,30),(99,68),(192,65)] i

abbrev G := Grid.graph edges
def initial (i : Fin 10) : Fin 5 := ![0,0,1,2,3,4,3,0,2,1] i
def finished (i : Fin 10) : Fin 5 := ![1,0,2,2,3,4,3,0,1,2] i

theorem coordinates : Grid.test edges points := by decide +kernel
theorem planar : G.Simple ∧ G.Planar :=
  ⟨Grid.simple coordinates,(Grid.straight coordinates).planar⟩

theorem initial_ok : G.ProperOn {0}ᶜ initial := by
  have t : ∀ e, (edges e).1 ≠ 0 → (edges e).2 ≠ 0 →
      initial (edges e).1 ≠ initial (edges e).2 := by decide +kernel
  rintro x i y j ⟨e,h⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t e i j
  exact (t e j i).symm

theorem joined : 4 ∈ G.island (twoColors 0 initial (initial 1) (initial 4)) 1 := by
  let S := twoColors 0 initial (initial 1) (initial 4)
  have a : (1 : Fin 10) ∈ G.island S 1 := G.island_self ⟨by decide,.inl rfl⟩
  have b : (6 : Fin 10) ∈ G.island S 1 := island_step a ⟨by decide,.inr rfl⟩ ⟨10,rfl⟩
  have c : (7 : Fin 10) ∈ G.island S 1 := island_step b ⟨by decide,.inl rfl⟩ ⟨11,rfl⟩
  exact island_step c ⟨by decide,.inr rfl⟩ ⟨12,rfl⟩

def changeAt (i : Fin 10) := i = 2 ∨ i = 8 ∨ i = 9

theorem component (i : Fin 10) :
    i ∈ G.island (twoColors 0 initial (initial 2) (initial 3)) 2 ↔ changeAt i := by
  let S := twoColors 0 initial (initial 2) (initial 3)
  have a : (2 : Fin 10) ∈ G.island S 2 := G.island_self ⟨by decide,.inl rfl⟩
  have b : (8 : Fin 10) ∈ G.island S 2 := island_step a ⟨by decide,.inr rfl⟩ ⟨13,rfl⟩
  have c : (9 : Fin 10) ∈ G.island S 2 := island_step b ⟨by decide,.inl rfl⟩ ⟨14,rfl⟩
  have t : ∀ e, (edges e).1 ∈ S → (edges e).2 ∈ S →
      (changeAt (edges e).1 ↔ changeAt (edges e).2) := by
    simp only [S,twoColors,Set.mem_setOf_eq,changeAt]
    decide +kernel
  constructor
  · intro h
    refine h.2 changeAt ?_ (.inl rfl)
    rintro x u y v ⟨e,z⟩
    rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t e u v
    exact (t e v u).symm
  rintro (rfl|rfl|rfl)
  · exact a
  · exact b
  exact c

theorem separated : 3 ∉ G.island (twoColors 0 initial (initial 2) (initial 3)) 2 :=
  fun h => (show ¬changeAt 3 by unfold changeAt; decide) ((component _).mp h)

theorem swapped (i : Fin 10) :
    finished i = if i = 0 then 1 else G.interchange 0 initial 2 3 i := by
  classical
  unfold interchange
  simp only [component,changeAt,Equiv.swap_apply_def]
  revert i
  decide +kernel

theorem proper : G.Proper 5 finished := by
  have t : ∀ e, finished (edges e).1 ≠ finished (edges e).2 := by decide +kernel
  rintro x y ⟨e,h⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t e
  exact (t e).symm

end Xu.Kempe
