import XuGraph.Chapter04.Whitney
import XuGraph.Chapter01.Fan

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {Y : Finset V} {k : ℕ}

namespace Chain

structure Fan (R : E → V → V → Prop) (x : V) (Y : Finset V) (k : ℕ) where
  outside : x ∉ Y
  tip : Fin k → V
  ends : ∀ i, tip i ∈ Y
  branch : ∀ i, Chain R x (tip i)
  simple : ∀ i, (branch i).Simple
  first : ∀ i, ∀ z ∈ (branch i).vertices, z ∈ Y → z = tip i
  separate : ∀ i j, i ≠ j → ∀ z ∈ (branch i).vertices, z ∈ (branch j).vertices → z = x

namespace Fan
variable (F : Fan R x Y k)

def width (_ : Fan R x Y k) := k

noncomputable def tips := univ.image F.tip

theorem injective : Function.Injective F.tip := by
  intro i j h
  by_contra n
  have b := F.separate i j n _ (F.branch i).end_mem (by rw [h];exact (F.branch j).end_mem)
  exact F.outside (b ▸ F.ends i)

theorem tip_count : F.tips.card = k := by
  rw [tips,card_image_of_injective _ F.injective,card_univ,Fintype.card_fin]

theorem subset : F.tips ⊆ Y := by
  intro y m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact F.ends i

theorem width_le : F.width ≤ Y.card := by simpa [width,F.tip_count] using card_le_card F.subset

theorem path {ends : E → Sym2 V} (ok : Compatible R ends) (i) : (F.branch i).Path :=
  (F.branch i).simple_path ok (F.simple i)

end Fan

def toSink (R : E → V → V → Prop) (Y : Finset V) :
    DGraph (Option V) ({p : V × V // ∃ e, R e p.1 p.2} ⊕ ↥Y) :=
  ⟨⟨none⟩,Sum.elim (fun p => (some p.val.1,some p.val.2)) (fun y => (some y.val,none))⟩

theorem sink_step (x y : V) : (toSink R Y).Arc (some x) (some y) ↔ ∃ e, R e x y := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,t⟩|z,h⟩
    · change (some a,some b) = (some x,some y) at h
      simp only [Prod.mk.injEq,Option.some.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact t
    simp [toSink] at h
  exact fun t => ⟨.inl ⟨(x,y),t⟩,rfl⟩

theorem sink_arc (x : V) : (toSink R Y).Arc (some x) none ↔ x ∈ Y := by
  constructor
  · rintro ⟨p|⟨z,u⟩,h⟩
    · simp [toSink] at h
    change (some z,none) = (some x,(none : Option V)) at h
    exact Option.some.inj (Prod.mk.inj h).1 ▸ u
  exact fun h => ⟨.inr ⟨x,h⟩,rfl⟩

theorem sink_prefix (p : (toSink R Y).DirectedWalk (some x) none) :
    ∃ y ∈ Y, ∃ q : Chain R x y, q.Simple ∧
      (∀ z ∈ q.vertices, z ∈ Y → z = y) ∧ ∀ z ∈ q.vertices, some z ∈ p.vertices := by
  suffices ∃ y ∈ Y, ∃ q : Chain R x y,
      (∀ z ∈ q.vertices, z ∈ Y → z = y) ∧ ∀ z ∈ q.vertices, some z ∈ p.vertices by
    obtain ⟨y,t,q,a,b⟩ := this
    obtain ⟨l,h,s,_⟩ := q.erase_repetitions
    exact ⟨y,t,l,h,fun z i => a _ (s.subset i),fun z i => b _ (s.subset i)⟩
  generalize ea : some x = a, eb : (none : Option V) = b at p
  induction p generalizing x with
  | nil => cases ea.trans eb.symm
  | @cons a b c e h p ih =>
    subst a c
    by_cases t : x ∈ Y
    · exact ⟨x,t,.nil x,fun _ i _ => List.mem_singleton.mp i,
        fun _ i => List.mem_cons.mpr (.inl (congrArg some (List.mem_singleton.mp i)))⟩
    cases b with
    | none => exact (t ((sink_arc _).mp ⟨e,h⟩)).elim
    | some z =>
      obtain ⟨f,w⟩ := (sink_step _ _).mp ⟨e,h⟩
      obtain ⟨y,v,q,m,n⟩ := ih (x := z) rfl rfl
      refine ⟨y,v,.cons f w q,?_,?_⟩
      · intro u i j
        rcases List.mem_cons.mp i with rfl|i
        · contradiction
        exact m _ i j
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (n _ i)

end Chain
end Xu
