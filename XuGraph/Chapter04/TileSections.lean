import XuGraph.Chapter04.TileCatalogue

namespace Xu.Tiling.Template
open LevelSearch

variable {m n h j a b u v : ℕ} {T : Fin m → Template n} {C L : List Bands}

def matchesAt (C : List Bands) (p : Bands) : ℕ :=
  (C.filter fun q => compatible p q).length

def joinCount (C L : List Bands) := (L.map (matchesAt C)).sum

def usedCount (C L : List Bands) := (L.filter fun p => matchesAt C p != 0).length

def Report (T : Fin m → Template n) (C L : List Bands) (a b : ℕ) : Prop :=
  combine T L C ∧ joinCount C L = a ∧ usedCount C L = b

theorem follow {R : List Bands} (l : Report T C L a b) (r : Report T C R u v) :
    Report T C (L ++ R) (a+u) (b+v) := by
  refine ⟨?_,?_,?_⟩
  · rw [combine,List.all_append,Bool.and_eq_true]
    exact ⟨l.1,r.1⟩
  · rw [joinCount,List.map_append,List.sum_append]
    exact congrArg₂ (· + ·) l.2.1 r.2.1
  · rw [usedCount,List.filter_append,List.length_append]
    exact congrArg₂ (· + ·) l.2.2 r.2.2

def slice (C : List Bands) (j h : ℕ) := (C.drop j).take h

theorem stitch (l : Report T C (slice C j h) a b)
    (r : Report T C (C.drop (j+h)) u v) :
    Report T C (C.drop j) (a+u) (b+v) := by
  have k := follow l r
  rwa [slice,← List.drop_drop,List.take_append_drop] at k

theorem finish (s : (C.drop j).isEmpty) : Report T C (C.drop j) 0 0 := by
  rw [List.isEmpty_iff.mp s]
  simp [Report,combine,joinCount,usedCount]

theorem from_start (h : Report T C (C.drop 0) a b) : Report T C C a b := by
  rwa [List.drop_zero] at h

end Xu.Tiling.Template
