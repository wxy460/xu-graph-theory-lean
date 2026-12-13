import XuGraph.Chapter06.ColorCounting
import XuGraph.Chapter02.TreeDegrees
import Mathlib.Algebra.Group.Fin.Basic

namespace Xu.UGraph
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {k : ℕ}

def colorDifferences (G : UGraph V E) (r : V) [NeZero k] (c : V → Fin k) :
    Fin k × (E → Fin k) := (c r,fun e => c (G.startAt e) - c (G.finishAt e))

theorem Connected.differences_injective (h : G.Connected) (r : V) [NeZero k] :
    Function.Injective (G.colorDifferences r (k := k)) := by
  intro c d a
  have eq (x y) (f : G.Adj x y) : c x - d x = c y - d y := by
    obtain ⟨e,t⟩ := f
    have b : c (G.startAt e) - c (G.finishAt e) = d (G.startAt e) - d (G.finishAt e) :=
      congrFun (congrArg Prod.snd a) e
    rcases Sym2.eq_iff.mp ((G.at_pair e).trans t) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sub_eq_sub_iff_sub_eq_sub.mp b
    exact (sub_eq_sub_iff_sub_eq_sub.mp b).symm
  funext v
  apply sub_eq_zero.mp
  induction h r v with
  | refl => exact sub_eq_zero.mpr (congrArg Prod.fst a)
  | tail _ e ih => exact (eq _ _ e).symm.trans ih

theorem proper_differences [NeZero k] (G : UGraph V E) (c : V → Fin k) (r : V) :
    G.Proper k c ↔ ∀ e, (G.colorDifferences r c).2 e ≠ 0 := by
  constructor
  · intro h e
    exact sub_ne_zero.mpr (h _ _ ⟨e,(G.at_pair e).symm⟩)
  rintro h a b ⟨e,t⟩
  have d : c (G.startAt e) ≠ c (G.finishAt e) := sub_ne_zero.mp (h e)
  rcases Sym2.eq_iff.mp ((G.at_pair e).trans t) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d
  exact d.symm

variable [Fintype V] [Fintype E]

theorem Tree.differences_bijective (t : G.Tree) (r : V) [NeZero k] :
    Function.Bijective (G.colorDifferences r (k := k)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Connected.differences_injective t.1 r,?_⟩
  have u : Fintype.card E + 1 = Fintype.card V := (G.tree_size.mp t).2
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,← u,pow_succ,mul_comm]

def Tree.paintingEquiv (t : G.Tree) (r : V) (k : ℕ) [NeZero k] :
    G.Paintings k ≃ Fin k × (E → {i : Fin k // i ≠ 0}) :=
  let b := Equiv.ofBijective _ (t.differences_bijective r (k := k))
  let a : G.Paintings k ≃ {p : Fin k × (E → Fin k) // ∀ e, p.2 e ≠ 0} :=
    Equiv.subtypeEquiv b fun c => G.proper_differences c r
  a.trans {
    toFun := fun u => (u.val.1,fun e => ⟨u.val.2 e,u.property e⟩)
    invFun := fun z => ⟨(z.1,fun e => (z.2 e).val),fun e => (z.2 e).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem Tree.colorCount (t : G.Tree) (k : ℕ) :
    G.colorCount k = k * (k-1)^(G.order-1) := by
  cases k with
  | zero => simp [colorCount_zero]
  | succ k =>
    obtain ⟨r⟩ := G.vertices
    have u : Fintype.card E + 1 = G.order := (G.tree_size.mp t).2
    rw [UGraph.colorCount,Nat.card_congr (t.paintingEquiv r _),
      Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_subtype_compl (· = (0 : Fin (k+1))),Fintype.card_subtype_eq,
      Fintype.card_fin,← u,Nat.add_sub_cancel,Nat.add_sub_cancel]

theorem Connected.color_upper (h : G.Connected) (k : ℕ) :
    G.colorCount k ≤ k * (k-1)^(G.order-1) := by
  obtain ⟨T,t⟩ := G.spanning_tree_iff.mpr h
  have j (c : G.Paintings k) : (G.onEdges T).Proper k c.val :=
    fun _ _ ⟨d,a⟩ => c.property _ _ ⟨d.val,a⟩
  let f : G.Paintings k → (G.onEdges T).Paintings k := fun c => ⟨_,j c⟩
  have i : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun v : (G.onEdges T).Paintings k => v.val) e)
  exact (Nat.card_le_card_of_injective f i).trans (Tree.colorCount t k).le

end
end Xu.UGraph
