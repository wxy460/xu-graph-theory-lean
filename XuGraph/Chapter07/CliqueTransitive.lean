import XuGraph.Chapter07.CliquePower

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

def send (p q : Dart V) : Equiv.Perm V :=
  let f := Equiv.swap p.base q.base
  f.trans (Equiv.swap (f p.tip) q.tip)

theorem sent (p q : Dart V) : replace (send p q) p = q := by
  let f := Equiv.swap p.base q.base
  have i : f p.base = q.base := Equiv.swap_apply_left _ _
  have j : q.base ≠ f p.tip := i ▸ f.injective.ne p.ne
  apply Dart.ext
  · change Equiv.swap (f p.tip) q.tip (f p.base) = q.base
    rw [i,Equiv.swap_apply_of_ne_of_ne j q.ne]
  exact Equiv.swap_apply_left _ _

theorem transitive : PointTransitive (joined (V := V)) :=
  fun p q => ⟨⟨replace (send p q),preserve (send p q)⟩,sent p q⟩

theorem vt (P : Ports G W) (c : G.Complete) (d : H.Complete) :
    PointTransitive (graph P H).Adj := by
  intro p q
  let f := darts P c
  obtain ⟨a,i⟩ := transitive (f p) (f q)
  refine ⟨⟨(f.trans a.val).trans f.symm,?_⟩,?_⟩
  · intro x y
    simp only [Equiv.trans_apply,criterion P c d,show darts P c = f by rfl,
      Equiv.apply_symm_apply]
    exact a.property _ _
  exact (f.symm_apply_eq.mpr i)

theorem parameters [NeZero n] (P : Choice n) :
    let R := graph P (clique (Fin n))
    R.Simple ∧ R.Connected ∧ R.Regular n ∧ R.order = (n+1)*n ∧
      2*R.size = (n+1)*n*n ∧ PointTransitive R.Adj := by
  let R := graph P (clique (Fin n))
  have d : R.Regular n := by
    intro p
    rw [show R = graph P (clique (Fin n)) from rfl,degree,
      UGraph.complete_degree _ (is_clique _),UGraph.order,Fintype.card_fin]
    exact Nat.sub_add_cancel (NeZero.pos n)
  have e : R.order = (n+1)*n := by simp [UGraph.order]
  exact ⟨simple P _ (is_clique _).1.1 (is_clique _).1,
    connected P _ (UGraph.complete_connected _ (is_clique _))
      (UGraph.complete_connected _ (is_clique _)),d,e,
    (R.regular_count d).symm.trans (congrArg (· * n) e),vt P (is_clique _) (is_clique _)⟩

theorem six (P : Choice 5) :
    let R := graph P (clique (Fin 5))
    R.order = 30 ∧ R.size = 75 ∧ R.Regular 5 ∧ R.Connected ∧ R.Simple ∧
      PointTransitive R.Adj ∧ ¬ HasModel R.Adj := by
  obtain ⟨s,c,r,v,e,t⟩ := parameters P
  exact ⟨v,by omega,r,c,s,t,counterexample.2 P⟩

end Double

end Replacement

end
end Xu
