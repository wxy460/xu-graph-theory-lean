import XuGraph.Chapter03.ChildBoundary

namespace Xu.UGraph
open Set
variable {V E I : Type*} {G : UGraph V E} {x y : V} {A : Set V}
  {X Y : V → Prop} {L : I → V → Prop}

def FitsBetween (G : UGraph V E) (X Y : V → Prop) :=
  ∀ a b, Y a → Y b → a ≠ b → ∀ S T, G.Middle a b S → G.Middle a b T → Disjoint S T →
    (∀ t ∈ S, ¬X t) ∨ (∀ t ∈ T, ¬X t)

def FewShared (X Y : V → Prop) :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → X a → X b → X c → Y a → Y b → Y c → False

theorem Middle.transmit (m : G.Middle x y A) (h : ∀ t ∈ A, ¬X t)
    (p : ∀ a b, G.Adj a b → ∃ i, L i a ∧ L i b)
    (q : ∀ i a b, L i a → ¬X a → G.Adj a b → L i b) :
    (∃ i, L i x ∧ L i y) ∧ (¬X x → ∀ i, L i x → L i y) := by
  obtain ⟨_,_,_,j,⟨x',d,v,a,e⟩,y',g,w,b,f⟩ := m
  change x' = x at d
  change y' = y at g
  subst x' y'
  have send (i : I) (l : L i v) : L i y := by
    have t : G.StableOn A (L i) := fun u s z t k =>
      ⟨fun r => q i _ _ r (h _ s) k,fun r => q i _ _ r (h _ t) (G.adj_symm k)⟩
    exact q i _ _ (j _ t _ a _ b l) (h _ b) (G.adj_symm f)
  obtain ⟨i,u,l⟩ := p _ _ e
  exact ⟨⟨i,u,send i l⟩,fun z t b => send t (q t _ _ b z e)⟩

theorem cycle_fit [Nonempty I] {C : Finset E} (c : Chain.CycleEdges G.step C)
    (m : ∀ v, Y v → ∃ e ∈ C, G.Inc e v)
    (k : FewShared X Y) (r : (G.onEdges C).FitsBetween X Y)
    (cover : ∀ v, Y v → ∃ i, L i v)
    (p : ∀ a b, (G.onEdges C).Adj a b → ∃ i, L i a ∧ L i b)
    (q : ∀ i a b, L i a → ¬X a → (G.onEdges C).Adj a b → L i b) :
    ∃ i, ∀ v, Y v → L i v := by
  have pair (a b : V) (u : Y a) (v : Y b) (d : a ≠ b) :
      (∃ i, L i a ∧ L i b) ∧ (¬X a → ∀ i, L i a → L i b) := by
    by_cases e : (G.onEdges C).Adj a b
    · exact ⟨p _ _ e,fun z i h => q i _ _ h z e⟩
    obtain ⟨A,B,l,t,g⟩ := cycle_middle c (m _ u) (m _ v) d e
    exact (r _ _ u v d _ _ l t g).elim (fun h => l.transmit h p q) (fun h => t.transmit h p q)
  by_cases free : ∃ a, Y a ∧ ¬X a
  · obtain ⟨a,u,z⟩ := free
    obtain ⟨i,l⟩ := cover _ u
    refine ⟨i,fun b v => ?_⟩
    by_cases d : a = b
    · exact d ▸ l
    exact (pair _ _ u v d).2 z i l
  push Not at free
  by_cases some : ∃ a, Y a
  · obtain ⟨a,u⟩ := some
    by_cases two : ∃ b, Y b ∧ a ≠ b
    · obtain ⟨b,v,d⟩ := two
      obtain ⟨i,l,t⟩ := (pair _ _ u v d).1
      refine ⟨i,fun w j => ?_⟩
      by_cases h : a = w
      · exact h ▸ l
      by_cases g : b = w
      · exact g ▸ t
      exact (k a b w d h g (free _ u) (free _ v) (free _ j) u v j).elim
    obtain ⟨i,l⟩ := cover _ u
    exact ⟨i,fun b v => (show a = b from by_contra fun d => two ⟨b,v,d⟩) ▸ l⟩
  exact ⟨Classical.arbitrary I,fun a u => (some ⟨a,u⟩).elim⟩

namespace Representation
open scoped Classical
variable [Fintype V] [Fintype E] (R : G.PlaneGraph) {b : ∃ v, v ≠ x}
  {D : (R.restrict (G.offVertex x b)).Face}

theorem split_face (s : G.Simple) (r : G.Robust univ) (n : 3 ≤ G.order)
    (t : (G.dropVertex x b).Robust univ) (l : 3 ≤ (G.dropVertex x b).order)
    (p : R.point x ∈ D.points) (Z : {w // w ≠ x} → Prop)
    (a : ∀ v, Z v → (R.restrict (G.offVertex x b)).touches D v)
    (few : FewShared (fun v => G.Adj x v.val) Z)
    (good : ((R.restrict (G.offVertex x b)).rimGraph D).FitsBetween (fun v => G.Adj x v.val) Z) :
    ∃ W : R.Face, R.touches W x ∧ ∀ v, Z v → R.touches W v.val := by
  let J := G.offVertex x b
  let B := R.restrict J
  let L (W : {W : R.Face // R.Child D W}) (v : J.verts) := R.touches W.val v.val
  obtain ⟨W,e,_⟩ := R.child_closure B.compact.isClosed (R.restrict_sub J) D (subset_closure p)
  letI : Nonempty {W : R.Face // R.Child D W} := ⟨⟨W,e⟩⟩
  have cover (v : J.verts) (u : Z v) : ∃ w, L w v := by
    obtain ⟨w,h,j⟩ := R.child_closure B.compact.isClosed (R.restrict_sub J) D (a v u)
    exact ⟨⟨w,h⟩,j⟩
  have edge (u v : J.verts) (g : (B.rimGraph D).Adj u v) : ∃ w, L w u ∧ L w v := by
    obtain ⟨w,h,i,j⟩ := R.child_arc (D := D) g
    exact ⟨⟨w,h⟩,i,j⟩
  obtain ⟨w,h⟩ := cycle_fit (B.rim_cycle (restrict_simple s J) t l D)
    (fun v z => B.rim_inc t l (a v z)) few good cover edge
    (fun w _ _ => R.child_follow s r n t l w.property)
  exact ⟨w.val,R.child_at p w.property,h⟩

end Representation
end Xu.UGraph
