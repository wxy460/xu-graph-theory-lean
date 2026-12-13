import XuGraph.Chapter05.Ports

namespace Xu.Personnel
open Set
variable {X Y : Type*} (R : X → Y → Prop)

def Feasible := ∃ f : X ≃ Y, ∀ x, R x (f x)

abbrev E := {p : X × Y // R p.1 p.2}

def roster (f : X ≃ Y) : Set (E R) := {p | f p.val.1 = p.val.2}

variable [Nonempty X] [Nonempty Y]

def graph := Ports.graph (fun e : E R => e.val.1) (fun e => e.val.2)

theorem perfect_iff : Feasible R ↔ ∃ M, (graph R).PerfectMatching M := by
  simp only [graph,Ports.perfect]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨roster R f,fun x => ⟨⟨(x,f x),h x⟩,⟨rfl,rfl⟩,?_⟩,fun y => ?_⟩
    · rintro ⟨⟨u,v⟩,i⟩ ⟨a,b⟩
      exact Subtype.ext (Prod.ext b ((show f u = v from a).symm.trans (congrArg f b)))
    refine ⟨⟨(f.symm y,y),by simpa using h (f.symm y)⟩,
      ⟨f.apply_symm_apply _,rfl⟩,?_⟩
    rintro ⟨⟨u,v⟩,i⟩ ⟨a,b⟩
    exact Subtype.ext (Prod.ext (f.eq_symm_apply.mpr ((show f u = v from a).trans b)) b)
  rintro ⟨M,l,r⟩
  choose g w using fun x => (l x).exists
  let f (x : X) := (g x).val.2
  have j : Function.Injective f := by
    intro x t eq
    have k : g x = g t := (r (f t)).unique ⟨(w x).1,eq⟩ ⟨(w t).1,rfl⟩
    exact (w x).2.symm.trans ((congrArg (fun e : E R => e.val.1) k).trans (w t).2)
  have s : Function.Surjective f := by
    intro y
    obtain ⟨e,⟨m,q⟩,_⟩ := r y
    refine ⟨e.val.1,?_⟩
    have k := (l e.val.1).unique (w e.val.1) ⟨m,rfl⟩
    exact (congrArg (fun a : E R => a.val.2) k).trans q
  refine ⟨Equiv.ofBijective f ⟨j,s⟩,fun x => ?_⟩
  exact Eq.mp (congrArg (fun a => R a (g x).val.2) (w x).2) (g x).property

omit [Nonempty X] [Nonempty Y] in
theorem hall [Fintype X] [Fintype Y] [DecidableEq Y] [∀ x y, Decidable (R x y)]
    (q : Fintype.card X = Fintype.card Y) : Feasible R ↔
    ∀ S : Finset X, S.card ≤ (S.biUnion (fun x => Finset.univ.filter (R x))).card := by
  rw [← Xu.marriage _ q]
  simp [Feasible]

end Xu.Personnel
