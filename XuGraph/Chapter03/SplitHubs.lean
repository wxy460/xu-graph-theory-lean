import XuGraph.Chapter03.TwoHubs

namespace Xu.UGraph
open Set
open scoped Classical
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {x y : V} {e : E}
  [Fintype V] [Fintype E]

omit [Fintype E] in
theorem ThreeConnected.drop_robust (t : G.ThreeConnected) (y : V) (a : ∃ v, v ≠ y) :
    (G.dropVertex y a).Robust univ := by
  have r : G.Robust ({y} : Set V)ᶜ := by
    refine ⟨a,t.2.2.1 y,fun v => ?_⟩
    rw [show ({y} : Set V)ᶜ \ {v} = ({y,v} : Set V)ᶜ by ext;simp]
    exact t.2.2.2 y v
  exact (G.block_of_robust (G.offVertex y a) (G.off_full y a) r).robust

set_option maxHeartbeats 1150000 in
theorem ThreeConnected.split_hubs (t : G.ThreeConnected) (s : G.Simple)
    (m : 5 ≤ G.order) (q : G.NoWagner) (d : x ≠ y) (h : G.ends e = s(x,y))
    (r : G.Robust (UGraph.away x y)) (p : (G.contractEdge e d h).Planar) : G.Planar := by
  let a : ∃ v, v ≠ y := ⟨x,d⟩
  let K := G.dropVertex y a
  let u : {v // v ≠ y} := ⟨x,d⟩
  let b : ∃ v, v ≠ u := by
    obtain ⟨z,i,j⟩ := r.1
    exact ⟨⟨z,j⟩,fun l => i (congrArg Subtype.val l)⟩
  let J := K.offVertex u b
  let φ : J.verts ↪ V := ⟨fun i => i.val.val,fun _ _ l => Subtype.ext (Subtype.ext l)⟩
  have inside (v : J.verts) : φ v ∈ UGraph.away x y :=
    ⟨fun k => v.property (Subtype.ext k),v.val.property⟩
  have both (v w : J.verts) : (K.dropVertex u b).Adj v w ↔ G.Adj (φ v) (φ w) :=
    (K.drop_adj u b v w).trans (G.drop_adj y a v.val w.val)
  have core : (K.dropVertex u b).Robust univ := by
    apply r.pull_back φ inside _ (fun v w => (both v w).mpr)
    exact fun v i => ⟨⟨⟨v,i.2⟩,fun l => i.1 (congrArg Subtype.val l)⟩,rfl⟩
  have orderK : K.order + 1 = G.order := G.drop_order y a
  have orderB : (K.dropVertex u b).order + 1 = K.order := K.drop_order u b
  have sk : K.Simple := restrict_simple s _
  let H := G.contractEdge e d h
  have incl (v w : {z // z ≠ y}) (a' : K.Adj v w) : H.Adj v w :=
    (contract_distinct d h (distinct_adj sk a')).mpr (.inl ((G.drop_adj y a v w).mp a'))
  obtain ⟨j,o⟩ := preserves_of_adj sk (Function.Embedding.refl _) (H := H) incl
  obtain ⟨P⟩ := p
  let R := P.pull o
  obtain ⟨D,i,f⟩ := P.neighbors_pulled b o
  let X := fun v : J.verts => K.Adj u v.val
  let Y := fun v : J.verts => G.Adj y (φ v)
  have l (v : J.verts) : X v → G.Adj x (φ v) := (G.drop_adj y a u v.val).mp
  have edge : G.Adj x y := ⟨e,h⟩
  have few := q.few d edge r φ inside X Y l (fun _ => id)
  have good : ((R.restrict J).rimGraph D).FitsBetween X Y := by
    apply q.fits d edge φ inside X Y l (fun _ => id)
    rintro v w ⟨k,g⟩
    exact (both v w).mp ⟨k.val,g⟩
  have contact (v : J.verts) (z : Y v) : (R.restrict J).touches D v :=
    f v ((contract_distinct d h (Ne.symm v.property)).mpr (.inr (.inl ⟨rfl,z⟩)))
  obtain ⟨W,w,c⟩ := R.split_face sk (t.drop_robust y a) (by omega) core (by omega) i Y contact few good
  apply Planar.reinsert a W
  intro v g
  by_cases k : v = u
  · exact k.symm ▸ w
  exact c ⟨v,k⟩ g

theorem ThreeConnected.wagner_step (t : G.ThreeConnected) (s : G.Simple) (m : 5 ≤ G.order)
    (q : G.NoWagner) (ih : WagnerBelow.{u} G.order) : G.Planar := by
  obtain ⟨x,y,d,⟨e,h⟩,r⟩ := t.contractible
  apply t.split_hubs s m q d h r
  apply ih.all _ (q.descend (.contract d h (.refl _)))
  exact Fintype.card_subtype_lt (x := y) (p := (· ≠ y)) (fun l => l rfl)

end Xu.UGraph
