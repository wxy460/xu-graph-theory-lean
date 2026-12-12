import XuGraph.Chapter03.Figure324

namespace Xu.Figure323
open UGraph Finset
set_option maxHeartbeats 4200000

def edges : Fin 10 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(1,2),(1,3),(3,4),(4,2),(1,5),(3,5),(4,5),(2,5)]

def positions : Bool → Fin 6 → Grid.Point
  | false => ![(18,112),(92,26),(93,199),(273,19),(281,206),(169,110)]
  | true => ![(18,112),(92,26),(93,199),(165,83),(166,140),(284,113)]

def other : Bool → Fin 10 → Fin 6 × Fin 6
  | false => ![(0,4),(0,4),(0,5),(1,4),(2,4),(3,4),(1,5),(1,2),(2,3),(3,5)]
  | true => ![(0,4),(0,4),(0,5),(1,5),(2,5),(3,5),(1,4),(1,2),(2,3),(3,4)]

abbrev G := Grid.graph edges
abbrev H (b : Bool) := Grid.graph (other b)

theorem valid : ∀ b, Grid.test edges (positions b) := by decide +kernel

noncomputable def plane (b : Bool) := Grid.drawing (valid b)

theorem block : G.Block :=
  route_block G 0 [(0,1),(3,3),(7,5),(8,4),(5,2),(1,0)] (by decide +kernel) (by decide)

theorem no_bridge (e : Fin 10) : ¬G.Bridge e := by
  let z : Fin 10 → Fin 6 := ![2,1,0,5,5,5,3,1,3,4]
  have b : ∀ i, (edges i).1 ≠ z i ∧ (edges i).2 ≠ z i ∧
      G.Adj (edges i).1 (z i) ∧ G.Adj (edges i).2 (z i) := by unfold Adj;decide +kernel
  exact triangle_not_bridge (show G.ends e = s((edges e).1,(edges e).2) from rfl)
    (b e).1 (b e).2.1 (b e).2.2.1 (b e).2.2.2

def triangles : Fin 4 → Rim (Fin 6) (Fin 10) := ![
  ⟨0,[(0,1),(2,2),(1,0)],3,[(9,7,5),(6,7,5),(8,4,4),(5,4,4),(7,3,3),(4,3,3)]⟩,
  ⟨1,[(3,3),(7,5),(6,1)],0,[(8,5,4),(4,5,4),(9,1,2),(5,1,2),(2,1,2),(1,0,0)]⟩,
  ⟨3,[(4,4),(8,5),(7,3)],0,[(9,1,2),(5,1,2),(6,0,1),(3,0,1),(2,0,1),(1,0,0)]⟩,
  ⟨4,[(5,2),(9,5),(8,4)],0,[(7,3,3),(4,3,3),(6,0,1),(3,0,1),(2,0,1),(1,0,0)]⟩]

def outer : Bool → List (Fin 10 × Fin 6)
  | false => [(0,1),(3,3),(4,4),(5,2),(1,0)]
  | true => [(0,1),(6,5),(9,2),(1,0)]

theorem exterior (b : Bool) (e : Fin 10) :
    e ∈ (plane b).boundary (plane b).exterior ↔ (H b).Inc e 4 := by
  have a : ∀ t, routeOK G 0 (outer t) := by decide +kernel
  have k : ∀ t, ∀ d ∈ ((outer t).map Prod.fst).toFinset, Grid.Hull edges (positions t) d := by
    decide +kernel
  have j : ∀ t i, i ∈ ((outer t).map Prod.fst).toFinset ↔ (H t).Inc i 4 := by
    unfold Inc;decide +kernel
  exact ((plane b).boundary_exact (Grid.simple (valid b)).1 block.robust
    (route_cycle G _ _ (a b)) (fun d m => Grid.hull_edge (valid b) (k b d m)) e).trans (j b e)

theorem geometry (b : Bool) : (plane b).Realizes (H b) := by
  have a : ∀ t i j, (∀ e, (H t).Inc e i ↔ (H t).Inc e j) → i = j := by
    unfold Inc;decide +kernel
  have n : ∀ t e, ¬ (H t).Loop e := by unfold Loop;decide +kernel
  have v : ∀ i, Rim.valid G (triangles i) := by decide +kernel
  have q : ∀ t (i : Fin 4) e, e ∈ (triangles i).edges ↔ (H t).Inc e i.castSucc.castSucc := by
    unfold Inc;decide +kernel
  have h := (plane b).euler block.1
  change 6 + (plane b).faceCount = 10 + 2 at h
  apply (plane b).realize_missing 5 (by rw [Fintype.card_fin];omega) (a b) no_bridge (n b)
  intro i m
  by_cases l : i = 4
  · subst i;exact ⟨_,exterior b⟩
  have lo : i.val < 4 := by omega
  let k : Fin 4 := ⟨i.val,lo⟩
  obtain ⟨U,w,_⟩ := (plane b).peripheral_face (Rim.peripheral G _ (v k))
  exact ⟨U,fun e => (w e).trans (q b k e)⟩

theorem contrast :
    (H false).degree 4 = 5 ∧ (∀ i, (H true).degree i ≤ 4) ∧
    ¬(plane false).dual.Isomorphic (plane true).dual := by
  classical
  have p : (H false).degree 4 = 5 := by decide +kernel
  have q : ∀ i, (H true).degree i ≤ 4 := by decide +kernel
  refine ⟨p,q,?_⟩
  rintro ⟨j⟩
  let f := (geometry false).iso.some
  let g := (geometry true).iso.some
  obtain ⟨x,t⟩ := g.vertex.surjective (j.vertex (f.vertex 4))
  have w := g.degree_eq x
  rw [t,j.degree_eq,f.degree_eq,p] at w
  exact (by decide : ¬5 ≤ (4 : ℕ)) (w.trans_le (q x))

end Xu.Figure323
