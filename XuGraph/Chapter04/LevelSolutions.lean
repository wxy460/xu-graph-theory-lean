import XuGraph.Chapter04.LevelProfiles
import XuGraph.Chapter04.LevelChecks

namespace Xu.Tiling
open Finset
namespace LevelSearch
variable {m n i : ℕ} {A : Finset Arc}

structure Bands where
  width : ℤ
  height : ℤ
  intervals : List (ℤ × ℤ)
deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def bands (n : ℕ) (t : List Arc) (z : List ℤ) : Bands :=
  ⟨(t.map (balance z 0)).sum, height z n, t.map fun e => (height z e.1,difference z e)⟩

def increasing (n : ℕ) (z : List ℤ) :=
  (List.range n).all fun i => decide (height z i < height z (i+1))

def repeatGap (t : List Arc) (z : List ℤ) :=
  t.any fun e => t.any fun f => e != f && difference z e == difference z f

def verified (keep : Bands → Bool) (n : ℕ) (t : List Arc) (z : List ℤ) :=
  height z 0 == 0 && decide (0 < height z n) &&
    ((List.range n).all fun i => i == 0 || (t.map (balance z i)).sum == 0) &&
    (!increasing n z || repeatGap t z || keep (bands n t z))

def identified (keep : Bands → Bool) (n : ℕ) : List (List Arc) → List (List ℤ) → Bool
  | [], [] => true
  | t :: l, z :: k => verified keep n t z && identified keep n l k
  | _, _ => false

theorem has_values {keep : Bands → Bool} {l : List (List Arc)} {k : List (List ℤ)}
    {t} (h : identified keep n l k) (s : t ∈ l) : ∃ z, verified keep n t z := by
  induction l generalizing k with
  | nil => contradiction
  | cons u l ih =>
    cases k with
    | nil => contradiction
    | cons z k =>
      rw [identified,Bool.and_eq_true] at h
      rcases List.mem_cons.mp s with rfl|s
      · exact ⟨z,h.1⟩
      exact ih h.2 s

def AllFound (keep : Bands → Bool) (m n r : ℕ) :=
  ∀ t ∈ search m n r, ∃ z, verified keep n t z

theorem of_list {keep : Bands → Bool} {r} {k : List (List ℤ)}
    (h : identified keep n (search m n r) k) : AllFound keep m n r :=
  fun _ a => has_values h a

end LevelSearch

end Xu.Tiling
