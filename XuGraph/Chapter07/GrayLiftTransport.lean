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


def rename (g : Equiv.Perm V) (p : ℕ) : Equiv.Perm (Ledger V p) :=
  (Equiv.prodCongr g g).arrowCongr (Equiv.refl _)

theorem rename_add (g : Equiv.Perm V) (a b : Ledger V p) :
    rename g p (a + b) = rename g p a + rename g p b := rfl

theorem rename_step (g : Equiv.Perm V) (x y : V) (p : ℕ) :
    rename g p (step p x y) = step p (g x) (g y) := by
  ext e
  obtain ⟨⟨a,b⟩,rfl⟩ := (Equiv.prodCongr g g).surjective e
  change step p x y ((Equiv.prodCongr g g).symm ((Equiv.prodCongr g g) (a,b))) = _
  simp [step]

def shift (g : relGroup F) (d : Ledger V p) : relGroup (follow F p) := by
  let f := rename g.val p
  refine ⟨Equiv.prodCongr g.val (f.trans (Equiv.addRight d)),?_⟩
  intro a b
  change F a.1 b.1 ∧ b.2 = a.2 + step p a.1 b.1 ↔
    F (g.val a.1) (g.val b.1) ∧ f b.2 + d = f a.2 + d + step p (g.val a.1) (g.val b.1)
  rw [g.property,← f.injective.eq_iff (a := b.2) (b := a.2 + step p a.1 b.1)]
  simp only [f,rename_add,rename_step,add_right_comm _ d,add_left_inj]

theorem transport (s : Symmetric F) (g : relGroup F) (a b : Vertex F o p)
    (e : g.val (base a) = base b) :
    ∃ t : relGroup (joins F o p), t.val a = b ∧ ∀ x, base (t.val x) = g.val (base x) := by
  let f := shift g (tag b - rename g.val p (tag a))
  have w : f.val a.val = b.val := Prod.ext e (add_sub_cancel _ _)
  have i : ReflTransGen (follow F p) (o,0) (f.val a.val) := w.symm ▸ b.property
  let k := f.val.subtypePerm (stays (both s p) f a.property i)
  exact ⟨⟨k,fun _ _ => f.property _ _⟩,Subtype.ext w,fun _ => rfl⟩

theorem projection (s : Symmetric F) (r : ∀ x y, ReflTransGen F x y) (o : V) (p : ℕ) :
    Projection (joins F o p) F base := by
  refine ⟨onto r o p,fun _ _ i => ((link _ _).mp i).1,fun a y e => ⟨next a y e,⟨e,rfl⟩,rfl⟩,?_⟩
  intro a b e
  obtain ⟨t,j,k⟩ := transport s 1 a b e
  exact ⟨⟨t,k⟩,j⟩

theorem track (s : Symmetric F) (g : relGroup F) {a b c d : Vertex F o p}
    (e : joins F o p a b) (f : joins F o p c d)
    (i : g.val (base a) = base c) (j : g.val (base b) = base d) :
    ∃ t : relGroup (joins F o p), t.val a = c ∧ t.val b = d := by
  obtain ⟨t,rfl,h⟩ := transport s g a c i
  refine ⟨t,rfl,ext ((h b).trans j) ?_⟩
  rw [((link _ _).mp ((t.property _ _).mp e)).2,((link _ _).mp f).2,h b,j]

theorem moves (s : Symmetric F) (w : EdgeMotion F) (o : V) (p : ℕ) :
    EdgeMotion (joins F o p) := by
  intro a b c d e f
  obtain ⟨g,⟨i,j⟩|⟨i,j⟩⟩ := w ((link _ _).mp e).1 ((link _ _).mp f).1
  · obtain ⟨t,k⟩ := track s g e f i j
    exact ⟨t,.inl k⟩
  obtain ⟨t,k⟩ := track s g e (symm s _ _ f) i j
  exact ⟨t,.inr k⟩

end Lift

end Flags.Cubic

end
end Xu
