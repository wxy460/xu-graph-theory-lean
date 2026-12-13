import XuGraph.Chapter06.TopDegrees

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable [Fintype V] [Fintype E] [DecidableEq V]

namespace DegreeRace

variable [DecidableEq E] {n L : ℕ}

noncomputable def first (G : UGraph V E) (U : Finset (Finset E)) :=
  U.filter fun S => (G.onEdges S).ClassOne

theorem count (g : G.Complete) (h : Fintype.card V = n+1) (p : 0 < L)
    (m : threshold L ≤ n) (U : Finset (Finset E)) :
    L*(U.card - (first G U).card) ≤ 3*Fintype.card (Finset E) := by
  have c (x : V) : (G.incidentEdges x).card = n := by
    rw [G.incident_card g.1.1,G.complete_degree g,order,h]
    omega
  refine le_trans (Nat.mul_le_mul_left _ ?_) (few (large p m) c (thin g.1) h)
  have a : U \ first G U ⊆ bad G.incidentEdges := by
    intro S t
    obtain ⟨u,v⟩ := mem_sdiff.mp t
    exact not_first g.1 fun b => v (mem_filter.mpr ⟨u,b⟩)
  rw [← card_sdiff_of_subset (show first G U ⊆ U from filter_subset _ _)]
  exact card_le_card a

abbrev Links (n : ℕ) := (⊤ : SimpleGraph (Fin (n+1))).edgeSet

def all (n : ℕ) : UGraph (Fin (n+1)) (Links n) := asGraph ⊤

theorem full (n : ℕ) : (all n).Complete :=
  ⟨asGraph_simple _,fun x y h => (asGraph_adj _ x y).mpr h⟩

def sample (n : ℕ) (omitEmpty : Bool) : Finset (Finset (Links n)) :=
  if omitEmpty then univ.erase ∅ else univ

theorem two (n : ℕ) (p : 0 < n) : 2 ≤ Fintype.card (Finset (Links n)) := by
  have e : (0 : Fin (n+1)) ≠ Fin.last n := fun h =>
    (Nat.ne_of_gt p) (congrArg Fin.val h).symm
  obtain ⟨f,_⟩ := (full n).2 _ _ e
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨∅,{f},by simp⟩

theorem enough (n : ℕ) (p : 0 < n) (omitEmpty : Bool) :
    Fintype.card (Finset (Links n)) ≤ 2*(sample n omitEmpty).card := by
  have b := two n p
  cases omitEmpty <;> simp only [sample,Bool.false_eq_true,if_false,if_true,
    card_erase_of_mem (mem_univ _),card_univ] <;> omega

noncomputable def good (n : ℕ) (omitEmpty : Bool) := first (all n) (sample n omitEmpty)

theorem bounded (p : 0 < L) (m : threshold L ≤ n) (h : 0 < n) (o : Bool) :
    L*((sample n o).card - (good n o).card) ≤ 6*(sample n o).card := by
  have t := count (full n) (Fintype.card_fin _) p m (sample n o)
  have b := enough n h o
  exact t.trans (by omega)

end DegreeRace

end Xu.UGraph
