import XuGraph.Chapter07.PointGroup
import XuGraph.Chapter04.CubePaths
import Mathlib.GroupTheory.SemidirectProduct

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace CubeRoutes

abbrev aut (n : ℕ) := (graph n).pointGroup

def reindex (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Fin n → Equiv.Perm Bool) where
  toFun p :=
    { toFun b i := b (p.symm i)
      invFun b i := b (p i)
      left_inv b := by funext i; simp
      right_inv b := by funext i; simp
      map_mul' _ _ := rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Signed (n : ℕ) := (Fin n → Equiv.Perm Bool) ⋊[reindex n] Equiv.Perm (Fin n)

def onWord (q : Signed n) : Equiv.Perm (Word n) where
  toFun x i := q.left i (x (q.right.symm i))
  invFun y i := (q.left (q.right i)).symm (y (q.right i))
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

theorem onWord_at (q : Signed n) (x : Word n) (i : Fin n) :
    onWord q x i = q.left i (x (q.right.symm i)) := rfl

theorem changed_onWord (q : Signed n) (x y : Word n) :
    changed (onWord q x) (onWord q y) = (changed x y).map q.right.toEmbedding := by
  ext j
  obtain ⟨i,rfl⟩ := q.right.surjective j
  simp [mem_changed,onWord_at]

def action (n : ℕ) : Signed n →* aut n where
  toFun q := ⟨onWord q,by
    intro x y
    rw [graph,UGraph.asGraph_adj,UGraph.asGraph_adj]
    change #(changed x y) = 1 ↔ #(changed (onWord q x) (onWord q y)) = 1
    rw [changed_onWord,card_map]⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => rfl)

theorem action_inj (n : ℕ) : Function.Injective (action n) := by
  intro q u h
  have e (x : Word n) (i : Fin n) :
      q.left i (x (q.right.symm i)) = u.left i (x (u.right.symm i)) :=
    congrArg (fun p : aut n => p.val x i) h
  have a : q.left = u.left := funext fun i => Equiv.ext fun b => e (fun _ => b) i
  apply SemidirectProduct.ext a
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  have t := e (fun j => decide (j = q.right.symm i)) i
  rw [a] at t
  symm
  simpa using (u.left i).injective t

theorem change_dim {x y : Word n} (h : (graph n).Adj x y) : ∃ i, y = flip i x := by
  rw [graph,UGraph.asGraph_adj] at h
  obtain ⟨i,hi⟩ := card_eq_one.mp (show #(changed x y) = 1 from h)
  refine ⟨i,?_⟩
  funext j
  have t : x j ≠ y j ↔ j = i := by rw [← mem_changed,hi,mem_singleton]
  unfold flip
  split
  · rename_i b
    have ne := t.mpr b
    revert ne
    cases x j <;> cases y j <;> decide
  exact (not_ne_iff.mp (mt t.mp (by assumption))).symm

theorem dim_inj (x : Word n) : Function.Injective (fun i => flip i x) := by
  intro i j h
  by_contra d
  have e := congrFun (show flip i x = flip j x from h) i
  simp [flip,d] at e

theorem directions (p : aut n) (x : Word n) :
    ∃ q : Equiv.Perm (Fin n), ∀ i, p.val (flip i x) = flip (q i) (p.val x) := by
  choose q h using fun i => change_dim ((p.property x _).mp (toggle i x))
  have t : Function.Injective q := by
    intro i j e
    apply dim_inj x
    apply p.val.injective
    exact (h i).trans (e.symm ▸ (h j).symm)
  exact ⟨Equiv.ofBijective q ⟨t,Finite.surjective_of_injective t⟩,h⟩

end CubeRoutes

end
end Xu
