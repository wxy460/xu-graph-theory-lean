import XuGraph.Chapter06.AtlasCards

namespace Xu.UGraph
open Set
open scoped Classical
namespace Atlas
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {n a b m : ℕ}

def cards := cards1 ++ cards2 ++ cards3 ++ cards4 ++ cards5 ++ cards6
def twice := cards.filter Card.second
def once := cards.filter fun C => !C.second
def masks (n : ℕ) := (cards.filter (fun C => C.n == n)).map Card.a

theorem counts :
    cards.length = 143 ∧ once.length = 135 ∧ twice.length = 8 ∧
    ([1,2,3,4,5,6].map fun n => (masks n).length) = [1,1,2,6,21,112] ∧
    ([1,2,3,4,5,6].map fun n => (twice.filter (fun C => C.n == n)).length) = [0,0,1,0,4,3] :=
  by decide +kernel

set_option maxHeartbeats 4500000 in
theorem verified : cards.all Card.check := by decide +kernel

theorem checked {C : Card} (h : C ∈ cards) : C.check := List.all_eq_true.mp verified _ h

set_option maxHeartbeats 4500000 in
theorem signatures : (cards.map Card.key).Nodup := by decide +kernel

theorem distinct : cards.Nodup := List.Nodup.of_map _ signatures

theorem unique {C D : Card} (c : C ∈ cards) (d : D ∈ cards) (g : C.Fits G) (h : D.Fits H)
    (i : G.Isomorphic H) : C = D :=
  (List.nodup_map_iff_inj_on distinct).mp signatures _ c _ d (Card.iso_key g h i)

theorem complete (lo : 1 ≤ n) (hi : n ≤ 6) : Covers n (masks n) := by
  interval_cases n
  · rw [show masks 1 = masks1 by decide +kernel]
    exact cover1
  · rw [show masks 2 = masks2 by decide +kernel]
    exact cover2
  · rw [show masks 3 = masks3 by decide +kernel]
    exact cover3
  · rw [show masks 4 = masks4 by decide +kernel]
    exact cover4
  · rw [show masks 5 = masks5 by decide +kernel]
    exact cover5
  · rw [show masks 6 = masks6 by decide +kernel]
    exact cover6

theorem unique_label [Fintype V] (s : G.Simple) (c : G.Connected) (k : G.order ≤ 6) :
    ∃! C : Card, C ∈ cards ∧ C.Fits G := by
  haveI := G.vertices
  obtain ⟨a,t,r⟩ := complete (show 1 ≤ G.order from Fintype.card_pos) k G rfl s c
  obtain ⟨C,b,rfl⟩ := List.mem_map.mp t
  obtain ⟨b,n⟩ := List.mem_filter.mp b
  have w : C.Fits G := ⟨s,by rwa [beq_iff_eq.mp n]⟩
  exact ⟨C,⟨b,w⟩,fun D h => unique h.1 b h.2 w
    ((iso_iff s.2 s.2).mpr ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩)⟩

theorem represent {C : Card} (h : C ∈ cards) :
    ∃ (s : SimpleGraph (Fin C.n)) (_ : Nonempty (Fin C.n)),
      (asGraph s).Connected ∧ C.Fits (asGraph s) := Card.realized (checked h)

theorem figure69 [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple)
    (c : G.Connected) (k : G.order ≤ 6) :
    (G.ClassTwo ↔ ∃ C ∈ twice, C.Fits G) ∧ (G.ClassOne ↔ ∃ C ∈ once, C.Fits G) := by
  obtain ⟨C,⟨b,w⟩,_⟩ := unique_label s c k
  have u := Card.classify (checked b) w
  constructor
  · refine ⟨fun h => ⟨C,List.mem_filter.mpr ⟨b,u.1.mp h⟩,w⟩,?_⟩
    rintro ⟨D,i,j⟩
    obtain ⟨m,t⟩ := List.mem_filter.mp i
    exact (Card.classify (checked m) j).1.mpr t
  refine ⟨fun h => ⟨C,List.mem_filter.mpr ⟨b,by simpa using u.2.mp h⟩,w⟩,?_⟩
  rintro ⟨D,i,j⟩
  obtain ⟨m,t⟩ := List.mem_filter.mp i
  exact (Card.classify (checked m) j).2.mpr (by simpa using t)

theorem card_numbers {C : Card} (h : C ∈ cards) [Fintype V] [Fintype E] [DecidableEq V]
    (g : C.Fits G) : G.order = C.n ∧ G.maxDegree = C.d ∧ G.chiEdge = C.k :=
  ⟨number g.2,(Card.optimal (checked h) g).1,(Card.optimal (checked h) g).2.1⟩

theorem range {C : Card} (h : C ∈ cards) : 1 ≤ C.n ∧ C.n ≤ 6 := by
  have t : cards.all (fun C => decide (1 ≤ C.n ∧ C.n ≤ 6)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t C h)

theorem exhaustive :
    cards.length = 143 ∧ cards.Nodup ∧ twice.length = 8 ∧
    (∀ C ∈ cards, ∃ (s : SimpleGraph (Fin C.n)) (_ : Nonempty (Fin C.n)),
        (1 ≤ C.n ∧ C.n ≤ 6) ∧ (asGraph s).Connected ∧ C.Fits (asGraph s)) ∧
    (∀ {V E : Type*} [Fintype V] (G : UGraph V E), G.Simple → G.Connected → G.order ≤ 6 →
      ∃! C : Card, C ∈ cards ∧ C.Fits G) ∧
    (∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : UGraph V E),
      G.Simple → G.Connected → G.order ≤ 6 → (G.ClassTwo ↔ ∃ C ∈ twice, C.Fits G)) :=
  ⟨counts.1,distinct,counts.2.2.1,fun _ h => by
    obtain ⟨s,v,q⟩ := represent h
    exact ⟨s,v,range h,q⟩,
    fun _ s c k => unique_label s c k,fun _ s c k => (figure69 s c k).1⟩

end Atlas

end Xu.UGraph
