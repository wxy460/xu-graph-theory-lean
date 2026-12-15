import XuGraph.Chapter07.DistanceLayers

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

variable [Fintype V] {r l m : ℕ}

structure StrongParameters (G : UGraph V E) (r l m : ℕ) : Prop where
  simple : G.Simple
  degree : ∀ x, G.valency x = r
  adjacent : ∀ x y, G.Adj x y → G.shared x y = l
  separate : ∀ x y, x ≠ y → ¬G.Adj x y → G.shared x y = m

namespace StrongParameters

variable (h : G.StrongParameters r l m) (p : 0 < m)
include h p

theorem two (n : x ≠ y) (e : ¬G.Adj x y) : G.distance x y = 2 := by
  have b : 0 < G.shared x y := p.trans_eq (h.separate x y n e).symm
  obtain ⟨z,f⟩ := Finset.card_pos.mp b
  exact nonadjacent_two n e ⟨z,(mem_filter.mp f).2⟩

theorem small : G.diameter ≤ 2 := by
  apply Chain.diameter_le.mpr
  intro x y
  by_cases n : x = y
  · subst y
    simp [Chain.distance_self]
  by_cases a : G.Adj x y
  · exact ((unit_iff h.simple x y).mpr a).trans_le (by decide)
  exact (h.two p n a).le

theorem connected : G.Connected :=
  G.diameter_finite.mp (ne_top_of_le_ne_top (by decide) (h.small p))

def backward (m : ℕ) (i : ℕ) : ℕ := if i = 1 then 1 else if i = 2 then m else 0
def level (r l m i : ℕ) : ℕ := if i = 1 then l else if i = 2 then r-m else 0
def forward (r l i : ℕ) : ℕ := if i = 0 then r else if i = 1 then r-1-l else 0

theorem numbers : G.IntersectionNumbers (backward m) (level r l m) (forward r l) := by
  intro i x y d
  have s := h.simple
  have t := sum_layers (h.small p) x y
  rw [zero_layer,one_layer s,h.degree] at t
  rcases small_layers (h.small p) x y with e|e|e
  · have b : i = 0 := by exact_mod_cast d.symm.trans e
    have eq := Chain.distance_zero.mp e
    subst i y
    have a : ¬G.Adj x x := (G.toSimpleGraph s).loopless.irrefl x
    have w : G.shared x x = r := by simpa [valency,shared] using h.degree x
    simp [zero_layer,one_layer s,level,forward,w,a]
  · have b : i = 1 := by exact_mod_cast d.symm.trans e
    have a := (unit_iff s x y).mp e
    subst i
    rw [if_pos a,h.adjacent x y a] at t
    have w : G.sectionSize x y 2 = r-1-l := by omega
    simp [backward,level,forward,zero_layer,a,one_layer s,h.adjacent x y a,w]
  have b : i = 2 := by exact_mod_cast d.symm.trans e
  have n : x ≠ y := fun hxy => by subst y; simp [distance,Chain.distance_self] at e
  have a : ¬G.Adj x y := fun a => by rw [(unit_iff s x y).mpr a] at e; contradiction
  subst i
  rw [if_neg a,h.separate x y n a] at t
  have w : G.sectionSize x y 2 = r-m := by omega
  simp [backward,level,forward,one_layer s,h.separate x y n a,w,beyond (h.small p)]

theorem regular : G.DistanceRegular := ⟨h.connected p,_,_,_,h.numbers p⟩

end StrongParameters

end UGraph

end
end Xu
