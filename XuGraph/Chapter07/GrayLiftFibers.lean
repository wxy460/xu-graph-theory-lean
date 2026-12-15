import XuGraph.Chapter07.GrayLiftBalance

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


variable {t : V → Ledger V p}

theorem loop_step (s : Symmetric F) (b : ∀ x, here F o x (t x)) (e : F x y) :
    step p x y - (t y - t x) ∈ closed s o p := by
  have h : here F o y (t x + step p x y) := (b x).tail ⟨e,rfl⟩
  rw [show step p x y - (t y - t x) = t x + step p x y + - t y by abel]
  exact join h (back s (b y))

theorem split [Fintype V] (s : Symmetric F) (i : t o = 0) (b : ∀ x, here F o x (t x))
    {d : Ledger V p} (a : d ∈ span F p) :
    d - send o t (changeAt o p d) ∈ closed s o p := by
  unfold span at a
  induction a using AddSubgroup.closure_induction with
  | mem v h =>
    obtain ⟨x,y,e,rfl⟩ := h
    rw [of_step,map_sub,send_unit i,send_unit i]
    exact loop_step s b e
  | zero => simp
  | add v w _ _ h k =>
    rw [map_add,map_add,add_sub_add_comm]
    exact (closed s o p).add_mem h k
  | neg v _ h =>
    rw [map_neg,map_neg,neg_sub_neg,← neg_sub]
    exact (closed s o p).neg_mem h

def components [Fintype V] [NeZero p] (s : Symmetric F)
    (i : t o = 0) (b : ∀ x, here F o x (t x)) :
    span F p ≃ closed s o p × (Away o → ZMod p) where
  toFun v := (⟨_,split s i b v.property⟩,changeAt o p v.val)
  invFun z := ⟨z.1.val + send o t z.2,(span F p).add_mem (used z.1.property) (send_mem b z.2)⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv := by
    rintro ⟨⟨d,h⟩,f⟩
    have k := balance (F := F) (x := o) (o := o) (d := d) h
    rw [zero_unit] at k
    apply Prod.ext
    · apply Subtype.ext
      change d + send o t f - send o t (changeAt o p (d+send o t f)) = d
      rw [map_add,k,zero_add,right_inverse b,add_sub_cancel_right]
    change changeAt o p (d + send o t f) = f
    rw [map_add,k,zero_add,right_inverse b]

def fibers (s : Symmetric F) (b : ∀ x, here F o x (t x)) :
    Vertex F o p ≃ V × closed s o p where
  toFun a := (base a,⟨tag a + -t (base a),join (x := base a) a.property (back s (b _))⟩)
  invFun z := ⟨(z.1,z.2.val + t z.1),join z.2.property (b z.1)⟩
  left_inv _ := ext rfl (neg_add_cancel_right _ _)
  right_inv _ := Prod.ext rfl (Subtype.ext (add_neg_cancel_right _ _))

theorem order [Fintype V] [NeZero p] (s : Symmetric F) (r : ∀ x y, ReflTransGen F x y) (o : V) :
    Nat.card (Vertex F o p) = Nat.card V * Nat.card (closed s o p) ∧
    Nat.card (span F p) = Nat.card (closed s o p) * p ^ (Nat.card V - 1) := by
  obtain ⟨t,i,b⟩ := travel r o p
  constructor
  · rw [Nat.card_congr (fibers s b),Nat.card_prod]
  rw [Nat.card_congr (components s i b),Nat.card_prod,Nat.card_fun]
  have k : Nat.card (Away o) = Nat.card V - 1 := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_compl (fun v => v = o)).trans (by simp)
  rw [k,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card]

end Lift

end Flags.Cubic

end
end Xu
