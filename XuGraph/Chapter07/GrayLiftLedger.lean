import XuGraph.Chapter07.GrayLiftWalk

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


abbrev here (F : V → V → Prop) (o x : V) (d : Ledger V p) :=
  ReflTransGen (follow F p) (o,0) (x,d)

def span (F : V → V → Prop) (p : ℕ) : AddSubgroup (Ledger V p) :=
  AddSubgroup.closure {d | ∃ x y, F x y ∧ step p x y = d}

theorem generator (a : F x y) (p : ℕ) : step p x y ∈ span F p :=
  AddSubgroup.subset_closure ⟨x,y,a,rfl⟩

theorem used {d : Ledger V p} (h : here F o x d) : d ∈ span F p := by
  have t (v : State V p) (a : ReflTransGen (follow F p) (o,0) v) : v.2 ∈ span F p := by
    induction a with
    | refl => exact (span F p).zero_mem
    | tail _ b ih =>
      rw [b.2]
      exact (span F p).add_mem ih (generator b.1 _)
  exact t _ h

theorem slide {x y : V} {a b : Ledger V p}
    (h : ReflTransGen (follow F p) (x,a) (y,b)) (d : Ledger V p) :
    ReflTransGen (follow F p) (x,d+a) (y,d+b) := by
  exact h.lift (p := follow F p) (fun v => (v.1,d+v.2)) (fun _ _ t => ⟨t.1,by
    change d + _ = d + _ + _
    rw [t.2,add_assoc]⟩)

theorem join {a b : Ledger V p} (i : here F o x a) (j : here F x y b) :
    here F o y (a+b) := i.trans (by simpa only [add_zero] using slide j a)

theorem back (s : Symmetric F) {a : Ledger V p} (i : here F o x a) : here F x o (-a) := by
  simpa using slide (ReflTransGen.symmetric (both s p) i) (-a)

def closed (s : Symmetric F) (o : V) (p : ℕ) : AddSubgroup (Ledger V p) where
  carrier := {a | here F o o a}
  zero_mem' := .refl
  add_mem' := fun i j => join i j
  neg_mem' := fun i => back s i

theorem scale [NeZero p] {A : AddSubgroup (Ledger V p)} {d : Ledger V p}
    (i : d ∈ A) (a : ZMod p) : a • d ∈ A := by
  have j := A.nsmul_mem i a.val
  rwa [show a.val • d = a • d by ext e; simp [nsmul_eq_mul]] at j

theorem travel (r : ∀ x y, ReflTransGen F x y) (o : V) (p : ℕ) :
    ∃ t : V → Ledger V p, t o = 0 ∧ ∀ x, here F o x (t x) := by
  choose f hf using onto r o p
  refine ⟨fun x => if x = o then 0 else tag (f x),if_pos rfl,fun x => ?_⟩
  dsimp only
  split
  · subst x;exact .refl
  have a : here F o (base (f x)) (tag (f x)) := (f x).property
  rwa [hf] at a

end Lift

end Flags.Cubic

end
end Xu
