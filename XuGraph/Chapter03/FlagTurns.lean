import XuGraph.Chapter03.FlagFibers

namespace Xu.UGraph.FlagPair
open Finset Equiv
open scoped Classical
noncomputable section
variable {V E F : Type*} {G : UGraph V E} {D : UGraph F E} {h k : ℕ}
  [Fintype V] [Fintype E] [Fintype F] (w : FlagPair G D h k)

include w

theorem partner (n : Fin 3) (a : Flag G D) : ∃! b, Agree n a b ∧ b ≠ a := by
  obtain ⟨b,c,l,e⟩ := card_eq_two.mp (w.two a n)
  have m (x) : Agree n a x ↔ x = b ∨ x = c := by
    have t := congrArg (fun s => x ∈ s) e
    simpa using Iff.of_eq t
  have p : Agree n a a := by fin_cases n <;> exact ⟨rfl,rfl⟩
  rcases (m a).mp p with rfl | rfl
  · exact ⟨c,⟨(m c).mpr (.inr rfl),l.symm⟩,fun y h => ((m y).mp h.1).resolve_left h.2⟩
  exact ⟨b,⟨(m b).mpr (.inl rfl),l⟩,fun y h => ((m y).mp h.1).resolve_right h.2⟩

def flip (n : Fin 3) (a : Flag G D) : Flag G D := (w.partner n a).exists.choose

theorem agree (n : Fin 3) (a : Flag G D) : Agree n a (w.flip n a) :=
  (w.partner n a).exists.choose_spec.1

theorem moved (n : Fin 3) (a : Flag G D) : w.flip n a ≠ a :=
  (w.partner n a).exists.choose_spec.2

theorem either (n : Fin 3) (a b : Flag G D) (l : Agree n a b) :
    b = a ∨ b = w.flip n a :=
  or_iff_not_imp_left.mpr fun d => (w.partner n a).unique ⟨l,d⟩ ⟨w.agree n a,w.moved n a⟩

theorem back (n : Fin 3) : Function.Involutive (w.flip n) := by
  intro a
  exact ((w.either n _ _ (agree_rev _ _ n (w.agree n a))).resolve_left (w.moved n a).symm).symm

def swap (n : Fin 3) : Perm (Flag G D) := Function.Involutive.toPerm _ (w.back n)

theorem zero (a : Flag G D) :
    (w.flip 0 a).i = a.i ∧ (w.flip 0 a).u = a.u ∧ (w.flip 0 a).v ≠ a.v :=
  ⟨(w.agree 0 a).1,(w.agree 0 a).2,fun t =>
    w.moved 0 a (Flag.ext t (w.agree 0 a).1 (w.agree 0 a).2)⟩

theorem one (a : Flag G D) :
    (w.flip 1 a).v = a.v ∧ (w.flip 1 a).u = a.u := w.agree 1 a

theorem last (a : Flag G D) :
    (w.flip 2 a).i = a.i ∧ (w.flip 2 a).v = a.v ∧ (w.flip 2 a).u ≠ a.u :=
  ⟨(w.agree 2 a).1,(w.agree 2 a).2,fun t =>
    w.moved 2 a (Flag.ext (w.agree 2 a).2 (w.agree 2 a).1 t)⟩

theorem commute (a : Flag G D) :
    w.flip 0 (w.flip 2 a) = w.flip 2 (w.flip 0 a) := by
  let b : Flag G D := ⟨(w.flip 0 a).v,a.i,(w.flip 2 a).u,
    (w.zero a).1 ▸ (w.flip 0 a).left,(w.last a).1 ▸ (w.flip 2 a).right⟩
  have m : b = w.flip 0 (w.flip 2 a) :=
    (w.either 0 _ b ⟨(w.last a).1.symm,rfl⟩).resolve_left fun h =>
      (w.zero a).2.2 ((congrArg Flag.v h).trans (w.last a).2.1)
  have n : b = w.flip 2 (w.flip 0 a) :=
    (w.either 2 _ b ⟨(w.zero a).1.symm,rfl⟩).resolve_left fun h =>
      (w.last a).2.2 ((congrArg Flag.u h).trans (w.zero a).2.1)
  exact m.symm.trans n

theorem hold {P : Flag G D → Prop} (n : Fin 3) (t : ∀ x, P x → P (w.flip n x))
    {a b} (l : Agree n a b) (p : P a) : P b := by
  rcases w.either n a b l with rfl | rfl
  · exact p
  exact t a p

omit w [Fintype V] [Fintype F] in
theorem over_face (l : ∀ i, ¬D.Loop i) (c : ∀ u, Chain.CycleEdges G.step (D.vertexCuts u))
    (P : Flag G D → Prop) (s : ∀ a b, Agree 0 a b → P a → P b)
    (t : ∀ a b, Agree 1 a b → P a → P b) {x y} (m : x.u = y.u) (p : P x) : P y := by
  let Q := fun i => ∃ a, a.i = i ∧ a.u = x.u ∧ P a
  have u : Q x.i := ⟨x,rfl,rfl,p⟩
  have v (i) (_ : i ∈ D.vertexCuts x.u) (j) (n : j ∈ D.vertexCuts x.u) (b : V)
      (e : G.Inc i b) (f : G.Inc j b) (q : Q i) : Q j := by
    obtain ⟨a,rfl,h,o⟩ := q
    exact ⟨⟨b,j,x.u,f,(inc_cut_iff l).mp n⟩,rfl,rfl,
      t ⟨b,a.i,a.u,e,a.right⟩ _ ⟨rfl,h.symm⟩ (s a _ ⟨rfl,rfl⟩ o)⟩
  obtain ⟨a,j,h,o⟩ := spread_cycle (c x.u) ((inc_cut_iff l).mpr x.right) Q u v y.i
    ((inc_cut_iff l).mpr (m.symm ▸ y.right))
  exact s a y ⟨j.symm,(h.trans m).symm⟩ o

theorem face_from (P : Flag G D → Prop) (s : ∀ a, P a → P (w.flip 0 a))
    (t : ∀ a, P a → P (w.flip 1 a)) {x y : Flag G D} (m : x.u = y.u) (p : P x) : P y :=
  over_face w.noLoop' (fun u => (w.face u).1) P (fun _ _ => w.hold 0 s)
    (fun _ _ => w.hold 1 t) m p

theorem vertex_from (P : Flag G D → Prop) (s : ∀ a, P a → P (w.flip 1 a))
    (t : ∀ a, P a → P (w.flip 2 a)) {x y : Flag G D} (m : x.v = y.v) (p : P x) : P y :=
  over_face w.noLoop (fun u => (w.vertex u).1) (fun a : Flag D G => P a.rev)
    (fun a b h => w.hold 2 t (a := a.rev) (b := b.rev) h)
    (fun a b h => w.hold 1 s (a := a.rev) (b := b.rev) ⟨h.2,h.1⟩) (x := x.rev) (y := y.rev) m p

theorem edge_from (P : Flag G D → Prop) (s : ∀ a, P a → P (w.flip 2 a))
    (t : ∀ a, P a → P (w.flip 0 a)) {x y : Flag G D} (m : x.i = y.i) (p : P x) : P y :=
  w.hold 0 t (a := ⟨x.v,x.i,y.u,x.left,m.symm ▸ y.right⟩) ⟨m.symm,rfl⟩
    (w.hold 2 s (a := x) ⟨rfl,rfl⟩ p)

end
end Xu.UGraph.FlagPair
