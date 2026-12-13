import XuGraph.Chapter07.SwapFiber
import XuGraph.Chapter07.SwapNormalize

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

theorem shared (a : Only S) (x y : V) :
    (base S).Adj x y ↔ x ≠ y ∧ ∃ p ∈ S, p x ≠ x ∧ p y ≠ y := by
  constructor
  · intro h
    exact ⟨h.1,swap x y,h.2,(points h.1).mpr (.inl rfl),(points h.1).mpr (.inr rfl)⟩
  rintro ⟨d,p,i,u,v⟩
  exact ⟨d,(endpoints (a _ i) d u v) ▸ i⟩

theorem preserve [Fintype V] (f : Alignment S T) :
    ∃ m : Perm V, ∀ x, ∀ g ∈ S, (g x ≠ x ↔ f.e g (m x) ≠ m x) := by
  let u : S → Perm V := Subtype.val
  let v : S → Perm V := fun g => f.e g
  have a : ∀ i, (u i).IsSwap := fun i => f.src _ i.2
  have b : Function.Injective u := Subtype.val_injective
  have c : ∀ i, (v i).IsSwap := fun i => f.dst _ ((f.steps _).mp i.2)
  have d : Function.Injective v := f.e.injective.comp b
  obtain ⟨m,t⟩ := relabel (common_size a b c d fun i j k h => f.joint i.2 j.2 k.2 (b.ne h))
  exact ⟨m,fun x _ i => t x ⟨_,i⟩⟩

theorem reconstruct [Finite V] (f : Alignment S T) : Nonempty (base S ≃g base T) := by
  letI := Fintype.ofFinite V
  obtain ⟨m,t⟩ := preserve f
  refine ⟨m,fun {x y} => ?_⟩
  change (base T).Adj (m x) (m y) ↔ (base S).Adj x y
  rw [shared f.src,shared f.dst,m.injective.ne_iff]
  apply and_congr_right
  intro _
  symm
  refine f.e.exists_congr fun g => ?_
  rw [← f.steps g]
  exact and_congr_right fun h => and_congr (t x g h) (t y g h)

theorem isomorphism [Finite V] (a : Only S) (b : Only T) :
    Nonempty (base S ≃g base T) ↔ (network a).Isomorphic (network b) := by
  refine ⟨fun ⟨f⟩ => induce a b f,fun w => ?_⟩
  obtain ⟨f⟩ := normalize a b w
  exact reconstruct f

end Swaps

end Cayley

end
end Xu
