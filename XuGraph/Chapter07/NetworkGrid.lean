import XuGraph.Chapter01.ProductDistance
import XuGraph.Chapter07.NetworkParameters
import XuGraph.Chapter07.BoxProperties

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

def placement (σ : V ≃ Fin m) (τ : W ≃ Fin n) :
    V × W ≃ Fin m × Fin n := Equiv.prodCongr σ τ

theorem row_col (σ : V ≃ Fin m) (τ : W ≃ Fin n) {a b : V × W}
    (h : (G.cartesian H).Adj a b) :
    (placement σ τ a).1 = (placement σ τ b).1 ∨
      (placement σ τ a).2 = (placement σ τ b).2 :=
  ((G.cartesian_adj H _ _).mp h).elim (fun t => Or.inr (congrArg τ t.2))
    (fun t => Or.inl (congrArg σ t.1))

theorem grid_size [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq W] (g : ∀ x, G.degree x ≤ m) (h : ∀ y, H.degree y ≤ n) :
    (G.cartesian H).order = G.order * H.order ∧ (G.cartesian H).maxDegree ≤ m+n := by
  refine ⟨(G.cartesian_counts H).1,(ports _ _).mpr ?_⟩
  rintro ⟨x,y⟩
  rw [G.cartesian_degree H]
  exact Nat.add_le_add (g _) (h _)

theorem project_route [Fintype V] [Fintype W] (a : G.Connected) (b : H.Connected) :
    ∃ r : V × W → V × W → V × W, ∀ x y, x ≠ y →
      (G.cartesian H).Adj x (r x y) ∧
        (G.cartesian H).distance x y = (G.cartesian H).distance (r x y) y + 1 ∧
        (x.1 ≠ y.1 → (r x y).2 = x.2) ∧ (x.1 = y.1 → (r x y).1 = x.1) := by
  obtain ⟨f,_,p⟩ := route a
  obtain ⟨g,_,q⟩ := route b
  refine ⟨fun x y => if x.1 = y.1 then (x.1,g x.2 y.2) else (f x.1 y.1,x.2),?_⟩
  rintro ⟨x,u⟩ ⟨y,v⟩ ne
  simp only [G.cartesian_adj H,G.cartesian_distance H]
  split
  next h =>
    have i := q u v (fun e => ne (Prod.ext h e))
    exact ⟨Or.inr ⟨rfl,i.1⟩,by rw [i.2.1,add_assoc],fun z => (z h).elim,fun _ => rfl⟩
  next h =>
    have i := p x y h
    exact ⟨Or.inl ⟨i.1,rfl⟩,by rw [i.2.1,add_right_comm],fun _ => rfl,fun z => (h z).elim⟩

end Boxes

end
end Xu
