import XuGraph.Chapter06.TotalComponents

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

namespace Recolor
open ColorTable

def pair (i : Fin 15) : ℕ × ℕ :=
  ![(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),
    (4,5),(4,6),(5,6)] i

def initial (x y : Fin 8) := (x.val ^^^ y.val) - 1

def reset (a b e p : ℕ) : ℕ :=
  let u := (a+1)/2
  let v := (b+1)/2
  if u = v then
    let r := (List.range 4).filter fun q => q != p && q != (p ^^^ u)
    (r[if e = a then 0 else 1]?.getD 0) + 1
  else if e = a then
    (if p = 0 ∨ p = u then v else u) + 1
  else if p = 0 ∨ p = v then (u ^^^ v) + 1 else 1

def finish (i : Fin 15) (x y : Fin 8) :=
  let (a,b) := pair i
  let e := initial x y
  if x = y then x.val/2 + 1 else if e = 0 then 0
  else if e = a ∨ e = b then reset a b e (x.val/2)
  else e + 4 - (if a < e then 1 else 0) - (if b < e then 1 else 0)

theorem pairs : (∀ i, 1 ≤ (pair i).1 ∧ (pair i).1 < (pair i).2 ∧ (pair i).2 ≤ 6) ∧
    ∀ a b : Fin 7, 1 ≤ a.val → a < b → ∃! i, pair i = (a.val,b.val) := by
  unfold ExistsUnique
  decide +kernel

theorem initial_rows : Rows initial 6 ∧ Parts initial 2 := by
  unfold Rows Parts
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_rows (i : Fin 15) :
    Rows (finish i) 8 ∧ Vertices (finish i) ∧
    ∀ x y, (0 < finish i x y ↔ x = y ∨ x.val/2 ≠ y.val/2) ∧
      (x ≠ y → 0 < initial x y → (finish i x y ≤ 4 ↔
        initial x y = (pair i).1 ∨ initial x y = (pair i).2)) := by
  unfold Rows Vertices
  fin_cases i <;> decide +kernel

theorem final_coloring {G : UGraph (Fin 8) E} (s : G.Simple)
    (h : ∀ x y, G.Adj x y ↔ x.val/2 ≠ y.val/2) (i : Fin 15) :
    ∃ v c, G.TotalColoring 8 v c ∧ (∀ x, (v x).val + 1 = finish i x x) ∧
    ∀ e x y, G.ends e = s(x,y) → (c e).val + 1 = finish i x y := by
  obtain ⟨b,v,r⟩ := all_rows i
  have a : Represents (finish i) G := by
    refine ⟨s,fun x y => ?_⟩
    rw [h,(r x y).1]
    exact ⟨fun d => ⟨fun e => d (e ▸ rfl),.inr d⟩,fun p => p.2.resolve_left p.1⟩
  exact ⟨_,_,total b a v,vertex_at b v,fun _ _ _ j => paint_at b a j⟩

end Recolor

end Xu.UGraph
