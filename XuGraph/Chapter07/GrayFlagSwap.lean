import XuGraph.Chapter07.GrayFlagCount

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {I J : Type} {D : Bool → I → Bool → I} {L₀ : I → Flag R}

theorem Board.dual_flags [Finite V] [Finite W] (h : Board R) (e : Flag R → Flag R)
    (u : Function.Surjective e)
    (w : ∀ s i j, Joint s i j → Joint (!s) (e i) (e j)) : False := by
  choose v r using h.exists_right
  choose t l using h.exists_left
  let p (x) := (e ⟨(x,v x),r x⟩).val.2
  let q (y) := (e ⟨(t y,y),l y⟩).val.1
  have a (i : Flag R) : p i.val.1 = (e i).val.2 :=
    w false ⟨(_,v _),r i.val.1⟩ i rfl
  have b (i : Flag R) : q i.val.2 = (e i).val.1 :=
    w true ⟨(t _,_),l i.val.2⟩ i rfl
  have pp : Function.Surjective p := by
    intro y
    obtain ⟨j,i⟩ := u ⟨(t y,y),l y⟩
    exact ⟨_,(a j).trans (congrArg (fun z : Flag R => z.val.2) i)⟩
  have qq : Function.Surjective q := by
    intro x
    obtain ⟨j,i⟩ := u ⟨(x,v x),r x⟩
    exact ⟨_,(b j).trans (congrArg (fun z : Flag R => z.val.1) i)⟩
  have k := (Nat.bijective_iff_surjective_and_card _).mpr ⟨pp,h.equal⟩
  have d := (Nat.bijective_iff_surjective_and_card _).mpr ⟨qq,h.equal.symm⟩
  apply h.no
  refine ⟨Equiv.ofBijective _ k,Equiv.ofBijective _ d,fun x y => ?_⟩
  change R x y ↔ R (q y) (p x)
  constructor
  · intro m
    let i : Flag R := ⟨(x,y),m⟩
    change R (q i.val.2) (p i.val.1)
    rw [a,b]
    exact (e i).property
  intro m
  obtain ⟨i,g⟩ := u ⟨(q y,p x),m⟩
  have ij := congrArg Subtype.val g
  have f : i.val.1 = x := k.1 ((a i).trans (Prod.mk.inj ij).2)
  have j : i.val.2 = y := d.1 ((b i).trans (Prod.mk.inj ij).1)
  exact (congrArg₂ R f j).mp i.property

def Exchanges (D : Bool → I → Bool → I) (e : I → I) :=
  ∀ s i t, ∃ v, e (D s i t) = D (!s) (e i) v

theorem Plays.exchange [Finite V] [Finite W] (z : Plays R D) (h : Board R) {e : I → I}
    (u : Function.Surjective e) (w : Exchanges D e) : False := by
  obtain ⟨l,a⟩ := z
  apply h.dual_flags (l ∘ e ∘ l.symm) (l.surjective.comp (u.comp l.symm.surjective))
  intro s i j b
  obtain ⟨x,rfl⟩ := l.surjective i
  obtain ⟨y,rfl⟩ := l.surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  by_cases f : y = x
  · subst y;cases s <;> rfl
  have v (t : Bool) : Joint (!s) (l (e x)) (l (e (D s x t))) := by
    obtain ⟨k,d⟩ := w s x t
    rw [d]
    exact a.meet _ _ _
  rcases a.other h s x y b f with rfl|rfl <;> exact v _

end Flags.Cubic

end
end Xu
