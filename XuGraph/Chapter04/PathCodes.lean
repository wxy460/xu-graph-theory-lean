import XuGraph.Chapter04.ShortRoutes

namespace Xu.Chain
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {k : ℕ}

def Determined (R : E → V → V → Prop) :=
  ∀ ⦃e a b c⦄, R e a b → R e a c → b = c

theorem eq_of_edges (h : Determined R) (p q : Chain R x y) (a : p.edges = q.edges) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons => contradiction
  | @cons u b c e s p ih =>
    cases q with
    | nil => contradiction
    | @cons _ z _ f t q =>
      obtain ⟨rfl,m⟩ := List.cons.inj a
      obtain rfl := h s t
      rw [ih q m]

variable [Fintype E]

abbrev PathCode (E : Type*) [Fintype E] := Σ n : Fin (Fintype.card E + 1), Fin n.val → E

def encode (p : {p : Chain R x y // p.Path}) : PathCode E :=
  ⟨⟨p.val.length,Nat.lt_succ_of_le (List.Nodup.length_le_card p.property.1)⟩,p.val.edges.get⟩

theorem encode_injective (h : Determined R) :
    Function.Injective (encode (R := R) (x := x) (y := y)) := by
  intro p q e
  have t := congrArg (fun c : PathCode E => List.ofFn c.2) e
  change List.ofFn p.val.edges.get = List.ofFn q.val.edges.get at t
  rw [List.ofFn_get,List.ofFn_get] at t
  exact Subtype.ext (eq_of_edges h _ _ t)

theorem InnerPaths.le_zeta (h : Determined R) (p : InnerPaths R x y k) :
    k ≤ zeta R x y := by
  haveI : Fintype {p : Chain R x y // p.Path} := Fintype.ofInjective _ (encode_injective h)
  refine le_csSup (s := {j | InnerPaths R x y j}) ⟨Fintype.card {p : Chain R x y // p.Path},?_⟩ p
  rintro j ⟨L,rfl,n,_,t⟩
  let W := L.attach.map (fun q => (⟨q.val,t _ q.property⟩ : {p : Chain R x y // p.Path}))
  have m : W.Nodup := (List.nodup_attach.mpr n).map
    (fun _ _ i => Subtype.ext (congrArg (fun q : {p : Chain R x y // p.Path} => q.val) i))
  simpa [W] using m.length_le_card

omit [Fintype E] in
theorem directed_determined (D : DGraph V E) : Determined D.step :=
  fun _ _ _ _ u v => congrArg Prod.snd (u.symm.trans v)

omit [Fintype E] in
theorem undirected_determined (G : UGraph V E) : Determined G.step := by
  intro e a b c i j
  rcases Sym2.eq_iff.mp (i.symm.trans j) with h|h
  · exact h.2
  exact h.2.trans h.1

end Xu.Chain
