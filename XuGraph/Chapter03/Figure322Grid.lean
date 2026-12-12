import XuGraph.Chapter03.SubdrawingFaces
import XuGraph.Chapter03.Figure324

namespace Xu.Figure322
open UGraph
set_option maxHeartbeats 5600000

def edges : Fin 9 → Fin 6 × Fin 6 :=
  ![(0,1),(1,2),(4,2),(3,2),(3,4),(3,4),(3,0),(0,5),(0,4)]

def other : Fin 9 → Fin 5 × Fin 5 :=
  ![(0,2),(0,2),(2,3),(0,3),(3,4),(1,4),(0,1),(0,0),(1,2)]

def extra : Fin 15 → Fin 7 × Fin 7 :=
  ![(0,1),(1,2),(4,2),(3,2),(3,6),(3,4),(3,0),(0,5),(0,4),(6,4),
    (1,4),(2,6),(1,5),(2,5),(3,5)]

def coords : Fin 7 → Grid.Point := ![(-180,0),(170,0),(40,101),(-18,101),(4,58),(36,260),(9,87)]

abbrev G := Grid.graph edges
abbrev H := Grid.graph other
abbrev A := Grid.graph extra

theorem checked : Grid.test extra coords := by decide +kernel

noncomputable def grid := Grid.drawing checked

def faces (i : Fin 10) : Rim (Fin 7) (Fin 15) :=
  ([
  ⟨0,[(0,1),(12,5),(7,0)],1,[(14,3,3),(6,3,3),(4,3,3),(10,2,4),(9,2,4),(8,2,4),(5,2,4),(13,1,2),(11,1,2),(3,1,2),(2,1,2)]⟩,
  ⟨1,[(1,2),(13,5),(12,1)],0,[(11,4,6),(10,8,4),(9,8,4),(2,8,4),(14,6,3),(5,6,3),(4,6,3),(3,6,3),(8,0,0),(7,0,0),(6,0,0)]⟩,
  ⟨2,[(3,3),(14,5),(13,2)],0,[(11,9,6),(4,9,6),(9,8,4),(5,8,4),(2,8,4),(12,0,1),(10,0,1),(8,0,0),(7,0,0),(6,0,0),(1,0,1)]⟩,
  ⟨3,[(6,0),(7,5),(14,3)],0,[(4,11,6),(9,10,4),(8,10,4),(5,10,4),(13,1,2),(11,1,2),(3,1,2),(2,1,2),(12,0,1),(10,0,1),(1,0,1)]⟩,
  ⟨0,[(6,3),(5,4),(8,0)],0,[(9,11,6),(4,11,6),(14,12,5),(7,12,5),(13,1,2),(11,1,2),(3,1,2),(2,1,2),(12,0,1),(10,0,1),(1,0,1)]⟩,
  ⟨0,[(0,1),(10,4),(8,0)],1,[(12,13,5),(7,13,5),(9,11,6),(14,3,3),(6,3,3),(5,3,3),(4,3,3),(13,1,2),(11,1,2),(3,1,2),(2,1,2)]⟩,
  ⟨1,[(1,2),(2,4),(10,1)],0,[(11,4,6),(9,4,6),(13,7,5),(12,7,5),(14,6,3),(5,6,3),(4,6,3),(3,6,3),(8,0,0),(7,0,0),(6,0,0)]⟩,
  ⟨2,[(3,3),(4,6),(11,2)],0,[(9,8,4),(5,8,4),(2,8,4),(14,7,5),(13,7,5),(12,0,1),(10,0,1),(8,0,0),(7,0,0),(6,0,0),(1,0,1)]⟩,
  ⟨2,[(11,6),(9,4),(2,2)],0,[(13,7,5),(14,6,3),(5,6,3),(4,6,3),(3,6,3),(12,0,1),(10,0,1),(8,0,0),(7,0,0),(6,0,0),(1,0,1)]⟩,
  ⟨3,[(5,4),(9,6),(4,3)],0,[(14,7,5),(13,1,2),(11,1,2),(3,1,2),(2,1,2),(12,0,1),(10,0,1),(8,0,0),(7,0,0),(6,0,0),(1,0,1)]⟩] : List (Rim (Fin 7) (Fin 15))).get i

theorem table : ∃ g : Fin 10 ≃ grid.Face, ∀ i e, e ∈ grid.boundary (g i) ↔ e ∈ (faces i).edges := by
  have b : A.Block := route_block A 0 [(0,1),(1,2),(2,4),(9,6),(4,3),(14,5),(7,0)]
    (by decide +kernel) (by decide)
  have t := grid.euler b.1
  change 7 + grid.faceCount = 15 + 2 at t
  obtain ⟨f,j,_⟩ := grid.face_table faces (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_fin];omega)
  exact ⟨f,j⟩

theorem connected : G.Connected := by
  have a : ∀ x : Fin 6, ∃ y, (x = y ∨ G.Adj x y) ∧ (y = 0 ∨ G.Adj y 0) := by
    unfold Adj;decide +kernel
  have t (x y : Fin 6) (b : x = y ∨ G.Adj x y) : G.related.r x y := by
    rcases b with rfl|m
    · exact .refl
    exact Relation.ReflTransGen.single m
  have p (x : Fin 6) : G.related.r x 0 := by
    obtain ⟨y,h,k⟩ := a x
    exact G.related.trans (t x y h) (t y 0 k)
  exact fun x y => G.related.trans (p x) (G.related.symm (p y))

abbrev J : Set (Fin 9) := {4}

def vertex : Fin 6 ⊕ ↥J ↪ Fin 7 where
  toFun := Sum.elim Fin.castSucc (fun _ => 6)
  inj' := by unfold Function.Injective;decide +kernel

def place (b : Bool) : Pieces J → Fin 15
  | .inl e => e.val.castLE (by decide)
  | .inr (_,a) => if b = a then 4 else 9

def pick (b : Bool) : Pieces J ↪ Fin 15 :=
  ⟨place b,by unfold Function.Injective;cases b <;> decide +kernel⟩

theorem pullback : ∃ b, (G.subdivide J).Preserves A vertex (pick b) := by
  have k := Sym2.eq_iff.mp (show s(G.startAt 4,G.finishAt 4) = s(3,4) from G.at_pair 4)
  have m (b : Bool) (e : ↥(Jᶜ : Set (Fin 9))) :
      Sym2.map vertex ((G.subdivide J).ends (.inl e)) = A.ends (pick b (.inl e)) := by
    change Sym2.map vertex s(.inl (G.startAt e.val),.inl (G.finishAt e.val)) = _
    rw [Sym2.map_mk]
    have q : ∀ i : ↥(Jᶜ : Set (Fin 9)),
        (G.ends i.val).map Fin.castSucc = A.ends (pick false (.inl i)) := by decide +kernel
    have p := q e
    rw [← G.at_pair] at p
    exact p
  rcases k with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨false,?_⟩
    rintro (e|⟨⟨e,h⟩,_|_⟩)
    · exact m _ _
    · change e = 4 at h;subst e
      simp only [subdivide,partStart,partFinish,l,Sym2.map_mk];rfl
    change e = 4 at h;subst e
    simp only [subdivide,partStart,partFinish,r,Sym2.map_mk];rfl
  refine ⟨true,?_⟩
  rintro (e|⟨⟨e,h⟩,_|_⟩)
  · exact m _ _
  · change e = 4 at h;subst e
    simp only [subdivide,partStart,partFinish,l,Sym2.map_mk];exact Sym2.eq_swap
  change e = 4 at h;subst e
  simp only [subdivide,partStart,partFinish,r,Sym2.map_mk];exact Sym2.eq_swap

end Xu.Figure322
