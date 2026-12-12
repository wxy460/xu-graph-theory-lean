import XuGraph.Chapter01.Cartesian

namespace Xu
variable {V W E F A : Type*} {R : E → V → V → Prop} {S : F → W → W → Prop}
  {T : A → V × W → V × W → Prop}

namespace Chain

def CartesianRelation (R : E → V → V → Prop) (S : F → W → W → Prop)
    (T : A → V × W → V × W → Prop) :=
  ∀ x y, (∃ t, T t x y) ↔ ((∃ e, R e x.1 y.1) ∧ x.2 = y.2) ∨
    (x.1 = y.1 ∧ ∃ f, S f x.2 y.2)

theorem product_distance (h : CartesianRelation R S T) (x y : V × W) :
    distance T x y = distance R x.1 y.1 + distance S x.2 y.2 := by
  apply le_antisymm
  · have a : distance T x (y.1,x.2) ≤ distance R x.1 y.1 := by
      apply map_distance (S := T) (fun u => (u,x.2))
      intro e u v eh
      exact distance_one.mpr (.inr ((h _ _).mpr (.inl ⟨⟨e,eh⟩,rfl⟩)))
    have b : distance T (y.1,x.2) y ≤ distance S x.2 y.2 := by
      apply map_distance (S := T) (fun v => (y.1,v))
      intro f u v fh
      exact distance_one.mpr (.inr ((h _ _).mpr (.inr ⟨rfl,f,fh⟩)))
    exact (triangle T x _ y).trans (add_le_add a b)
  · apply le_iInf
    intro p
    induction p with
    | nil => simp [distance_self]
    | @cons a b c e step p ih =>
      have left := triangle R a.1 b.1 c.1
      have right := triangle S a.2 b.2 c.2
      have next : distance R a.1 b.1 + distance S a.2 b.2 ≤ 1 := by
        rcases (h a b).mp ⟨e,step⟩ with ⟨m,eq⟩ | ⟨eq,m⟩
        · rw [eq,distance_self,add_zero]
          exact distance_one.mpr (.inr m)
        · rw [eq,distance_self,zero_add]
          exact distance_one.mpr (.inr m)
      change _ ≤ ((p.length + 1 : ℕ) : ℕ∞)
      rw [Nat.cast_add,Nat.cast_one,add_comm _ (1 : ℕ∞)]
      refine (add_le_add left right).trans ?_
      rw [add_add_add_comm]
      exact add_le_add next ih

theorem product_diameter [Fintype V] [Fintype W] (v : Nonempty V) (w : Nonempty W)
    (h : CartesianRelation R S T) : diameter T = diameter R + diameter S := by
  apply le_antisymm
  · exact diameter_le.mpr fun x y => (product_distance h x y).trans_le
      (add_le_add (distance_le_diameter _ _ _) (distance_le_diameter _ _ _))
  · obtain ⟨a,b,ab⟩ := diametral R v
    obtain ⟨c,d,cd⟩ := diametral S w
    rw [← ab,← cd]
    exact (product_distance h (a,c) (b,d)).symm.trans_le (distance_le_diameter _ _ _)

end Chain

namespace DGraph
variable (D : DGraph V E) (H : DGraph W F)

theorem cartesian_distance (x y : V × W) :
    (D.cartesian H).distance x y = D.distance x.1 y.1 + H.distance x.2 y.2 :=
  by apply Chain.product_distance; exact D.cartesian_arc H

theorem cartesian_diameter [Fintype V] [Fintype W] :
    (D.cartesian H).diameter = D.diameter + H.diameter :=
  Chain.product_diameter D.vertices H.vertices (D.cartesian_arc H)

end DGraph

namespace UGraph
variable (G : UGraph V E) (H : UGraph W F)

theorem cartesian_distance (x y : V × W) :
    (G.cartesian H).distance x y = G.distance x.1 y.1 + H.distance x.2 y.2 :=
  by apply Chain.product_distance; exact G.cartesian_adj H

theorem cartesian_diameter [Fintype V] [Fintype W] :
    (G.cartesian H).diameter = G.diameter + H.diameter :=
  Chain.product_diameter G.vertices H.vertices (G.cartesian_adj H)

end UGraph
end Xu
