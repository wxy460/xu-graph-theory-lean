import XuGraph.Chapter07.GrayIncidence
import Mathlib.GroupTheory.Sylow

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

theorem Board.turn (h : Board R) : Board (flip R) := by
  refine ⟨h.right,h.left,?_,?_,?_⟩
  · intro y x b a i j
    obtain ⟨p,q,w,c,d⟩ := h.move x y a b i j
    exact ⟨q,p,fun s t => w t s,d,c⟩
  · intro g f w y x
    exact (h.linked f g (fun t s e => (w s t e).symm) x y).symm
  rintro ⟨p,q,w⟩
  exact h.no ⟨q,p,fun x y => w y x⟩

theorem Board.exists_right (h : Board R) (x : V) : ∃ y, R x y := by
  have f : Nonempty {y // R x y} := (Nat.card_pos_iff.mp (by rw [h.left];decide)).1
  obtain ⟨y,b⟩ := f
  exact ⟨y,b⟩

theorem Board.exists_left (h : Board R) (y : W) : ∃ x, R x y :=
  h.turn.exists_right y

def motion (R : V → W → Prop) : Subgroup (Equiv.Perm V × Equiv.Perm W) where
  carrier := {p | Iso R p.1 p.2}
  one_mem' _ _ := Iff.rfl
  mul_mem' := by
    intro g f p q x y
    exact (q x y).trans (p _ _)
  inv_mem' := by
    intro g p x y
    simpa using (p (g.1.symm x) (g.2.symm y)).symm

def L (R : V → W → Prop) : motion R →* Equiv.Perm V :=
  (MonoidHom.fst _ _).comp (motion R).subtype

def T (R : V → W → Prop) : motion R →* Equiv.Perm W :=
  (MonoidHom.snd _ _).comp (motion R).subtype

theorem keep (g : motion R) (x : V) (y : W) :
    R x y ↔ R (L R g x) (T R g y) := g.property _ _

theorem motion_ext {g f : motion R}
    (l : ∀ x, L R g x = L R f x) (r : ∀ y, T R g y = T R f y) : g = f :=
  Subtype.ext (Prod.ext (Equiv.ext l) (Equiv.ext r))

abbrev Flag (R : V → W → Prop) := {p : V × W // R p.1 p.2}

instance flagAction (R : V → W → Prop) : MulAction (motion R) (Flag R) where
  smul g p := ⟨(L R g p.val.1,T R g p.val.2),(keep g _ _).mp p.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

open MulAction

theorem Board.flags (h : Board R) : IsPretransitive (motion R) (Flag R) := by
  constructor
  rintro ⟨⟨u,v⟩,a⟩ ⟨⟨x,y⟩,b⟩
  obtain ⟨p,q,w,rfl,rfl⟩ := h.move u v x y a b
  exact ⟨⟨(p,q),w⟩,rfl⟩

theorem Board.count [Finite V] [Finite W] (h : Board R) :
    Nat.card (Flag R) = Nat.card V * 3 := by
  letI := Fintype.ofFinite V
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype R),Nat.card_sigma]
  simp [h.left]

theorem Board.equal [Finite V] [Finite W] (h : Board R) : Nat.card V = Nat.card W := by
  let e : Flag R ≃ Flag (flip R) := ⟨fun p => ⟨p.val.swap,p.property⟩,
    fun p => ⟨p.val.swap,p.property⟩,fun _ => rfl,fun _ => rfl⟩
  have c := Nat.card_congr e
  rw [h.count,h.turn.count] at c
  omega

theorem Board.divides [Finite V] [Finite W] [Nonempty V] (h : Board R) :
    Nat.card V * 3 ∣ Nat.card (motion R) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y,a⟩ := h.exists_right x
  let p : Flag R := ⟨(x,y),a⟩
  letI := h.flags
  letI := Fintype.ofFinite (motion R)
  letI := Fintype.ofFinite (Flag R)
  have c := card_orbit_mul_card_stabilizer_eq_card_group (motion R) p
  simp only [← Nat.card_eq_fintype_card,orbit_eq_univ,Nat.card_univ,h.count] at c
  exact ⟨_,c.symm⟩

end Flags.Cubic

end
end Xu
