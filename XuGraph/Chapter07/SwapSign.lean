import XuGraph.Chapter07.SwapTree

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

theorem change_sign (a : Only S) {p q : Perm V} [Fintype V]
    (h : (network a).Adj p q) : sign q = -sign p := by
  have r := (a _ ((adjacent a p q).mp h)).sign_eq
  have e : sign q = sign p * sign (p⁻¹ * q) := by rw [← map_mul,mul_inv_cancel_left]
  rwa [r,mul_neg_one] at e

theorem count (a : Only S) [Fintype V] :
    (network a).order = (Fintype.card V).factorial := Fintype.card_perm

theorem bipartite [Fintype V] [Nontrivial V] (a : Only S) : (network a).Bipartite := by
  refine ⟨fun p => decide (sign p = 1),?_,?_⟩
  · obtain ⟨x,y,d⟩ := exists_pair_ne V
    rintro (_|_)
    · exact ⟨swap x y,by simp [sign_swap d]⟩
    exact ⟨1,by simp⟩
  intro p q h
  have t := change_sign a h
  rcases Int.units_eq_one_or (sign p) with e|e <;> simp [t,e]

theorem name_swap (e : V ≃ W) (i j : V) :
    e.permCongrHom (swap i j) = swap (e i) (e j) := by
  ext u
  obtain ⟨x,rfl⟩ := e.surjective u
  change e.permCongr (swap i j) (e x) = _
  rw [permCongr_apply,symm_apply_apply]
  exact e.injective.map_swap _ _ _

variable {U : Finset (Perm W)}

theorem rename (a : Only S) (b : Only U) (f : base S ≃g base U) (p : Perm V) :
    p ∈ S ↔ f.toEquiv.permCongrHom p ∈ U := by
  constructor
  · intro h
    obtain ⟨i,j,d,rfl⟩ := a p h
    rw [name_swap]
    exact (f.map_adj_iff.mpr (show (base S).Adj i j from ⟨d,h⟩)).2
  intro h
  obtain ⟨i,j,d,t⟩ := b _ h
  let e := f.toEquiv
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  have u : p = swap x y := e.permCongrHom.injective (t.trans (name_swap e x y).symm)
  rw [u]
  exact (f.map_adj_iff.mp (show (base U).Adj (e x) (e y) from ⟨d,t ▸ h⟩)).2

theorem induce (a : Only S) (b : Only U) (f : base S ≃g base U) :
    (network a).Isomorphic (network b) := by
  apply (UGraph.iso_iff (G := network a) (H := network b) (UGraph.asGraph_simple _).2 (UGraph.asGraph_simple _).2).mpr
  refine ⟨f.toEquiv.permCongrHom.toEquiv,fun x y => ?_⟩
  rw [adjacent,adjacent,rename a b f,map_mul,map_inv]
  rfl

end Swaps

end Cayley

end
end Xu
