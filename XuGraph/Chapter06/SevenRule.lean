import XuGraph.Chapter06.MarkBounds
import XuGraph.Chapter06.NearSeven
import XuGraph.Chapter06.LowTriangles

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

noncomputable def marks (G : UGraph V E) (x : V) := (G.near x).filter fun y =>
  (G.degree x = 2 ∨ G.degree x = 7 ∧ 3 ≤ G.degree y ∧ G.degree y ≤ 5) ∧ G.AtMostTriangle x y

theorem marked_edge (G : UGraph V E) (x : V) : marks G x ⊆ G.near x := filter_subset _ _

theorem oriented (h : G.EdgeTight 7) (x y : V) (m : y ∈ marks G x) : x ∉ marks G y := by
  intro n
  have a := (mem_filter.mp m).2.1
  have b := (mem_filter.mp n).2.1
  have z := h.sum_degrees (mem_near.mp (marked_edge G x m))
  omega

theorem two_marks (s : G.Simple) (d : G.degree x = 2) : (marks G x).card = 2 := by
  have e : marks G x = G.near x := by
    apply Subset.antisymm (marked_edge G x)
    intro y m
    refine mem_filter.mpr ⟨m,.inl d,?_⟩
    intro v w a b p q
    have c : ((G.near x).erase y).card ≤ 1 := by
      rw [card_erase_of_mem m,s.near_card,d]
    exact card_le_one.mp c v
      (mem_erase.mpr ⟨(Loopless.ne s.1 b).symm,mem_near.mpr a⟩) w
      (mem_erase.mpr ⟨(Loopless.ne s.1 q).symm,mem_near.mpr p⟩)
  rw [e,s.near_card,d]

theorem near_three (h : G.EdgeTight 7) (d : G.degree x = 7)
    (a : G.Adj x y) (p : G.degree y = 3) (b : G.Adj x z) (n : z ≠ y)
    (l : 3 ≤ G.degree z) (u : G.degree z ≤ 5) : z ∈ marks G x := by
  refine mem_filter.mpr ⟨mem_near.mpr b,.inr ⟨d,l,u⟩,?_⟩
  intro v _ i j _ _
  have ne : v ≠ y := by
    rintro rfl
    have := h.sum_degrees j
    omega
  exact (h.triangle_restriction a b (by omega) (by omega) n i (G.adj_symm j) ne).elim

theorem near_four (h : G.EdgeTight 7) (d : G.degree x = 7)
    (a : G.Adj x y) (p : G.degree y = 4) (b : G.Adj x z) (n : z ≠ y)
    (l : G.degree z = 4) (v : G.Adj x t) (u : G.degree t ≤ 5) (ty : t ≠ y) (tz : t ≠ z) :
    z ∈ marks G x :=
  mem_filter.mpr ⟨mem_near.mpr b,.inr ⟨d,by omega,by omega⟩,
    fun _ _ => h.one_common a b v p.le l.le u n ty tz⟩

def share (n d : ℕ) : ℕ :=
  if d = 2 then 90 else if d = 3 then 60 else
  if d = 4 then (if n = 1 then 60 else 30) else
  if d = 5 then (if n ≤ 2 then 30 else 15) else 0

noncomputable def send (G : UGraph V E) (x y : V) :=
  if G.degree x = 7 then
    if (G.lightNear 7 x).card = 0 then
      (if G.degree y = 6 ∧ (G.lowNear 7 x).card = 1 then 20 else 6)
    else share (G.lightNear 7 x).card (G.degree y)
  else if G.degree x = 6 ∧ G.degree y = 3 then 60
  else if G.degree x = 5 ∧ G.degree y = 4 then 30 else 0

noncomputable def receive (G : UGraph V E) (x : V) := ∑ y ∈ G.near x, send G y x
noncomputable def spend (G : UGraph V E) (x : V) := ∑ y ∈ G.near x, send G x y

def Balanced (G : UGraph V E) (x : V) : Prop :=
  360 + spend G x ≤ 60 * G.degree x + 30 * (marks G x).card + receive G x

theorem light_subset (G : UGraph V E) (x : V) : G.lightNear 7 x ⊆ G.lowNear 7 x := by
  intro y m
  obtain ⟨a,d⟩ := mem_lightNear.mp m
  exact mem_lowNear.mpr ⟨a,by omega⟩

theorem light_short (h : G.EdgeTight 7) (a : G.Adj x y) :
    (G.lightNear 7 x).card < G.degree y := by
  have := card_le_card (light_subset G x)
  have := h.low_count a
  omega

theorem paid (m : y ∈ G.lightNear 7 x) (d : G.degree x = 7) :
    send G x y = share (G.lightNear 7 x).card (G.degree y) := by
  have a := card_pos.mpr (show (G.lightNear 7 x).Nonempty from ⟨y,m⟩)
  simp [send,d,a.ne']

theorem light_spend (d : G.degree x = 7) (m : 0 < (G.lightNear 7 x).card) :
    spend G x = ∑ y ∈ G.lightNear 7 x, share (G.lightNear 7 x).card (G.degree y) := by
  symm
  have j : G.lightNear 7 x ⊆ G.near x := filter_subset _ _
  calc
    _ = ∑ y ∈ G.lightNear 7 x, send G x y := sum_congr rfl fun _ z => (paid z d).symm
    _ = spend G x := by
      apply sum_subset j
      intro y l z
      have n : ¬G.degree y + 2 ≤ 7 := fun q => z (mem_lightNear.mpr ⟨mem_near.mp l,q⟩)
      rw [send,if_pos d,if_neg m.ne']
      unfold share
      split_ifs <;> omega

end Seven

end Xu.UGraph
