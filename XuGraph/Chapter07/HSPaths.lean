import XuGraph.Chapter07.HSParity

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

def add (B : List V) (X : Finset V) (t : V × Tag) :=
  if t.1 ∈ X ∧ t.2.val < 8 ∧ ∀ z ∈ B, applyTo t.2 z = z then insert (applyTo t.2 t.1) X else X

def run (B : List V) (x : V) (path : List (V × Tag)) : Finset V :=
  path.foldl (add B) {x}

theorem add_subset {K : Team} (f : Contains K) (B : List V) (x : V)
    (t : V × Tag) {X : Finset V} (h : X ⊆ orbit (anchors K B) x) :
    add B X t ⊆ orbit (anchors K B) x := by
  unfold add
  split
  · rename_i s
    exact insert_subset (extend (h s.1)
      (member.mpr ⟨gen t.2,⟨f _ s.2.1,s.2.2⟩,rfl⟩)) h
  exact h

theorem reached {K : Team} (f : Contains K) (B : List V) (x : V) (path : List (V × Tag)) :
    run B x path ⊆ orbit (anchors K B) x := by
  have aux (X : Finset V) (h : X ⊆ orbit (anchors K B) x) :
      path.foldl (add B) X ⊆ orbit (anchors K B) x := by
    induction path generalizing X with
    | nil => exact h
    | cons t ts ih => exact ih _ (add_subset f B x t h)
  exact aux _ (singleton_subset_iff.mpr (here _ _))

theorem lower_step {K : Team} (f : Contains K) (B : List V) (x : V) (path : List (V × Tag))
    (k : ℕ) (c : (run B x path).card = k) {m : ℕ} (a : m ≤ Nat.card (anchors K (x :: B))) :
    k * m ≤ Nat.card (anchors K B) := by
  rw [← step K B x,← c]
  exact Nat.mul_le_mul (card_le_card (reached f B x path)) a

def paths0 : List (V × Tag) :=
  [(0,0),(54,0),(54,1),(54,2),(54,3),(54,4),(54,5),(54,6),(4,0),(4,1),(4,2),
    (4,3),(4,4),(4,7),(60,0),(60,1),(60,2),(60,3),(60,4),(60,5),(60,6),(60,7),
    (58,0),(58,2),(58,3),(58,4),(53,0),(53,1),(53,2),(53,3),(53,7),(55,0),(55,2),
    (55,5),(55,7),(52,1),(52,2),(52,3),(52,7),(56,0),(56,1),(56,7),(99,0),(99,1),
    (99,3),(99,5),(99,6),(99,7),(15,0),(15,2),(15,6),(15,7),(16,1),(16,3),(16,4),
    (16,5),(16,7),(20,1),(20,4),(20,7),(14,0),(14,4),(14,5),(13,1),(37,0),(37,1),
    (37,2),(37,4),(37,5),(96,4),(82,0),(82,4),(82,5),(69,1),(69,3),(69,7),(63,0),
    (63,2),(63,6),(63,7),(62,0),(62,1),(62,2),(25,0),(49,1),(49,2),(49,6),(35,2),
    (66,2),(66,5),(44,1),(44,3),(42,2),(42,6),(92,3),(48,2),(46,7),(68,7),(39,6)]

set_option maxHeartbeats 4000000 in
theorem reached0 : (run [] 0 paths0).card = 100 := by decide +kernel

def paths1 : List (V × Tag) :=
  [(1,1),(1,7),(18,1),(18,2),(18,3),(18,4),(18,5),(18,6),(9,3),(9,4),(9,6),
    (13,3),(13,6),(8,1),(8,2),(8,3),(8,6),(8,7),(17,3),(17,6),(5,2)]

set_option maxHeartbeats 4000000 in
theorem reached1 : (run [0] 1 paths1).card = 22 := by decide +kernel

def paths2 : List (V × Tag) :=
  [(2,2),(12,2),(12,3),(12,4),(12,6),(20,2),(20,3),(20,4),(20,5),(15,4),(15,5),
    (15,6),(9,2),(9,3),(21,2),(21,3),(6,4),(19,3),(18,3),(5,2)]

set_option maxHeartbeats 4000000 in
theorem reached2 : (run [1,0] 2 paths2).card = 21 := by decide +kernel

def paths3 : List (V × Tag) :=
  [(3,3),(16,3),(16,4),(16,5),(9,3),(9,4),(9,6),(10,4),(10,5),(10,6),(7,4),
    (7,5),(7,6),(5,6),(17,4),(17,5),(13,5),(14,4),(14,5)]

set_option maxHeartbeats 4000000 in
theorem reached3 : (run [2,1,0] 3 paths3).card = 20 := by decide +kernel

def paths4 : List (V × Tag) :=
  [(4,4),(4,5),(14,4),(14,5),(16,4),(16,5),(11,5),(11,6),(18,4),(18,5),(18,6),
    (10,6),(7,6),(20,4),(20,5)]

set_option maxHeartbeats 4000000 in
theorem reached4 : (run [3,2,1,0] 4 paths4).card = 16 := by decide +kernel

def paths5 : List (V × Tag) :=
  [(9,6),(12,6)]

set_option maxHeartbeats 4000000 in
theorem reached5 : (run [4,3,2,1,0] 9 paths5).card = 3 := by decide +kernel

def paths6 : List (V × Tag) :=
  [(23,1),(23,2),(23,3),(90,1),(90,2),(90,3),(90,4),(90,5),(90,6),(90,7),(40,1),
    (40,2),(40,3),(40,4),(40,5),(40,7),(25,1),(25,5),(51,2),(51,3),(51,4),(51,6),
    (51,7),(77,2),(77,3),(77,5),(77,7),(72,2),(72,4),(72,6),(72,7),(99,1),(99,2),
    (99,3),(99,7),(86,1),(86,2),(86,3),(86,4),(86,5),(86,6),(89,1),(89,4),(46,1),
    (46,3),(46,6),(46,7),(58,3),(58,4),(58,6),(32,2),(32,3),(32,4),(32,5),(32,7),
    (37,2),(42,1),(42,2),(42,3),(42,7),(33,6),(26,1),(45,3),(45,5),(53,4),(59,2),
    (59,7),(95,2),(79,5),(73,2),(70,6),(81,7),(80,1),(80,5),(85,2),(61,7)]

set_option maxHeartbeats 4000000 in
theorem reached6 : (run [0] 23 paths6).card = 77 := by decide +kernel

end HigmanSims

end
end Xu
