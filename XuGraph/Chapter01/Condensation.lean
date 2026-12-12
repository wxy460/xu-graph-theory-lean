import XuGraph.Chapter01.Topological
import XuGraph.Chapter01.Isomorphisms
import XuGraph.Chapter01.Kings

namespace Xu.DGraph
variable {V E W F : Type*} (D : DGraph V E)

abbrev SCC := Quotient D.strongRel

def componentOf (x : V) : D.SCC := Quotient.mk D.strongRel x

theorem component_eq (x y : V) :
    D.componentOf x = D.componentOf y ↔ D.Reaches x y ∧ D.Reaches y x :=
  ⟨Quotient.exact,fun h => Quotient.sound (show D.strongRel.r x y from h)⟩

def componentArc (A B : D.SCC) :=
  A ≠ B ∧ ∃ x y, D.componentOf x = A ∧ D.componentOf y = B ∧ D.Arc x y

def condensation : DGraph D.SCC {q : D.SCC × D.SCC // D.componentArc q.1 q.2} :=
  ⟨D.vertices.map D.componentOf,Subtype.val⟩

theorem condensation_simple : D.condensation.Simple :=
  ⟨fun e => e.property.1,Subtype.val_injective⟩

theorem condensation_arc {A B : D.SCC} : D.condensation.Arc A B ↔ D.componentArc A B := by
  refine ⟨?_,fun a => ⟨⟨(A,B),a⟩,rfl⟩⟩
  rintro ⟨⟨⟨x,y⟩,h⟩,eq⟩
  change (x,y) = (A,B) at eq
  cases eq
  exact h

theorem lift_component_path {A B : D.SCC} (h : D.condensation.Reaches A B)
    (x y : V) (hx : D.componentOf x = A) (hy : D.componentOf y = B) : D.Reaches x y := by
  induction h generalizing y with
  | refl => exact ((D.component_eq x y).mp (hx.trans hy.symm)).1
  | tail _ arc ih =>
    obtain ⟨_,u,v,hu,hv,a⟩ := D.condensation_arc.mp arc
    exact ((ih u hu).tail a).trans ((D.component_eq v y).mp (hv.trans hy.symm)).1

theorem condensation_acyclic : Chain.Acyclic D.condensation.step := by
  apply D.condensation.acyclic_iff.mpr
  intro A B arc h
  obtain ⟨ne,x,y,rfl,rfl,a⟩ := D.condensation_arc.mp arc
  exact ne ((D.component_eq x y).mpr ⟨.single a,D.lift_component_path h y x rfl rfl⟩)

theorem component_injective (h : Chain.Acyclic D.step) : Function.Injective D.componentOf := by
  intro x y eq
  obtain ⟨p,q⟩ := (D.component_eq x y).mp eq
  rcases p.cases_head with e|⟨z,a,r⟩
  · exact e
  exact (D.acyclic_iff.mp h _ _ a (r.trans q)).elim

theorem acyclic_of_map (H : DGraph W F) (f : V → W)
    (arc : ∀ x y, D.Arc x y → H.Arc (f x) (f y)) (h : Chain.Acyclic H.step) :
    Chain.Acyclic D.step := by
  refine D.acyclic_iff.mpr (fun x y a p => H.acyclic_iff.mp h _ _ (arc x y a) ?_)
  exact p.lift f (fun _ _ => arc _ _)

theorem condensation_iso (s : D.Simple) :
    Chain.Acyclic D.step ↔ D.Isomorphic D.condensation := by
  refine ⟨?_,fun ⟨p⟩ => D.acyclic_of_map _ p.vertex
    (fun _ _ a => (p.arc _ _).mp a) D.condensation_acyclic⟩
  intro h
  have inj := D.component_injective h
  let f := Equiv.ofBijective D.componentOf ⟨inj,Quotient.mk_surjective⟩
  refine (iso_iff s.2 D.condensation_simple.2).mpr ⟨f,?_⟩
  intro x y
  rw [D.condensation_arc]
  constructor
  · intro xy
    refine ⟨inj.ne (fun e => ?_),x,y,rfl,rfl,xy⟩
    subst y
    exact D.acyclic_iff.mp h _ _ xy .refl
  · rintro ⟨_,a,b,u,v,r⟩
    exact (inj u) ▸ (inj v) ▸ r

def Transitive :=
  D.Simple ∧ (∀ x y, D.Arc x y → ¬D.Arc y x) ∧ ∀ x y z, D.Arc x y → D.Arc y z → D.Arc x z

theorem component_comparable (t : D.Tournament) {A B : D.SCC} (ne : A ≠ B) :
    D.condensation.Arc A B ∨ D.condensation.Arc B A := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective A
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective B
  have xy : x ≠ y := fun e => ne (congrArg D.componentOf e)
  rcases (D.underlying_adj _ _).mp (t.2 x y xy) with a|a
  · exact .inl (D.condensation_arc.mpr ⟨ne,x,y,rfl,rfl,a⟩)
  exact .inr (D.condensation_arc.mpr ⟨ne.symm,y,x,rfl,rfl,a⟩)

theorem transitive_of_acyclic (s : D.Simple)
    (total : ∀ x y, x ≠ y → D.Arc x y ∨ D.Arc y x) (h : Chain.Acyclic D.step) :
    D.Transitive := by
  refine ⟨s,fun _ _ => D.acyclic_asymm h,?_⟩
  intro x y z a b
  have path : D.Reaches x z := (Relation.ReflTransGen.single a).tail b
  have ne : x ≠ z := by
    rintro rfl
    exact D.acyclic_asymm h a b
  exact (total x z ne).resolve_right (fun back => D.acyclic_iff.mp h _ _ back path)

theorem condensation_transitive (t : D.Tournament) : D.condensation.Transitive :=
  D.condensation.transitive_of_acyclic D.condensation_simple
    (fun _ _ => D.component_comparable t) D.condensation_acyclic

end Xu.DGraph
