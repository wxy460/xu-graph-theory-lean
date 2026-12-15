import XuGraph.Chapter07.CayleyConnectedModel

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

@[ext] structure Dart (V : Type) where
  base : V
  tip : V
  ne : base ≠ tip

def turn (p : Dart V) : Dart V := ⟨p.tip,p.base,p.ne.symm⟩

def joined (p q : Dart V) : Prop := (p.base = q.base ∧ p ≠ q) ∨ turn p = q

theorem flipback (p : Dart V) : turn (turn p) = p := rfl

theorem diff (p : Dart V) : turn p ≠ p := fun h => p.ne (congrArg Dart.base h.symm)

variable (P : Ports G W) (c : G.Complete)

def arrow (p : V × W) : Dart V := ⟨p.1,(next P p).1,external P c.1.1 p⟩

theorem reversed (p : V × W) : arrow P c (next P p) = turn (arrow P c p) := by
  ext <;> simp [arrow,turn,twice P p]

theorem inject : Function.Injective (arrow P c) := by
  intro p q h
  by_contra ne
  have e : port P p = port P q := by
    apply c.1.2
    rw [port,port,projected,projected]
    exact congrArg (fun t : Dart V => s(t.base,t.tip)) h
  rw [← (same_edge P ne).mp e,reversed] at h
  exact diff _ h.symm

theorem surject : Function.Surjective (arrow P c) := by
  rintro ⟨x,y,ne⟩
  obtain ⟨i,j,h⟩ := from_edge P (c.2 x y ne)
  exact ⟨(x,i),Dart.ext rfl (congrArg Prod.fst h)⟩

def darts : V × W ≃ Dart V := Equiv.ofBijective _ ⟨inject P c,surject P c⟩

theorem criterion (d : H.Complete) (p q : V × W) :
    (graph P H).Adj p q ↔ joined (darts P c p) (darts P c q) := by
  rw [complete_rule P d,joined,(darts P c).injective.ne_iff]
  change _ ↔ (p.1 = q.1 ∧ p ≠ q) ∨ turn (arrow P c p) = arrow P c q
  rw [← reversed,(inject P c).eq_iff]

include c in
theorem equivalent (d : H.Complete) :
    HasModel (graph P H).Adj ↔ HasModel (joined (V := V)) := by
  constructor
  · rintro ⟨B,i,⟨m⟩⟩
    refine ⟨B,i,⟨m.relabel (darts P c).symm fun p q => ?_⟩⟩
    rw [criterion P c d,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rintro ⟨B,i,⟨m⟩⟩
  exact ⟨B,i,⟨m.relabel (darts P c) (criterion P c d)⟩⟩

end Double

end Replacement

end
end Xu
