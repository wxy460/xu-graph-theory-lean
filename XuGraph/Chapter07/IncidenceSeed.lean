import XuGraph.Chapter07.FlagSeeds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def Paired (P : V → V → Prop) :=
  ∀ x y u v, P x y → P u v →
    ∃ p : Equiv.Perm V, (∀ a b, P a b ↔ P (p a) (p b)) ∧ p x = u ∧ p y = v

variable (A : SimpleGraph V)

def incidence (x : V) (w : A.edgeSet) := x ∈ w.val

instance [DecidableEq V] : DecidableRel (incidence A) :=
  fun x w => inferInstanceAs (Decidable (x ∈ w.val))

theorem incidence_transitive (t : Paired A.Adj) : Transitive (incidence A) := by
  intro x w y u f g
  have l := Sym2.other_spec (show x ∈ w.val from f)
  have r := Sym2.other_spec (show y ∈ u.val from g)
  obtain ⟨p,h,i,j⟩ := t x _ y _ (A.mem_edgeSet.mp (l.symm ▸ w.property))
    (A.mem_edgeSet.mp (r.symm ▸ u.property))
  let a : A ≃g A := ⟨p,fun {_ _} => (h _ _).symm⟩
  refine ⟨p,a.mapEdgeSet,?_,i,Subtype.ext ?_⟩
  · intro v z
    change v ∈ z.val ↔ p v ∈ z.val.map p
    simp [Sym2.mem_map]
  change w.val.map p = u.val
  rw [← l,← r,Sym2.map_mk,i,j]

variable [Fintype V] [DecidableEq V] [DecidableRel A.Adj]

theorem incidence_count (x : V) : #{w | incidence A x w} = A.degree x := by
  rw [← A.card_incidenceFinset_eq_degree, A.incidenceFinset_eq_filter]
  apply card_bij (fun w _ => w.val)
  · intro w h
    exact mem_filter.mpr ⟨A.mem_edgeFinset.mpr w.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro e h
  obtain ⟨i,j⟩ := mem_filter.mp h
  exact ⟨⟨e,A.mem_edgeFinset.mp i⟩,mem_filter.mpr ⟨mem_univ _,j⟩,rfl⟩

theorem incidence_seed (t : Paired A.Adj) (d : ∀ x, A.degree x = 4)
    (c : ∀ x y, A.Adj x y ∨ ∃ z, A.Adj x z ∧ A.Adj z y) :
    Seed (incidence A) (Fintype.card V) 4 := by
  refine ⟨rfl,?_,incidence_transitive A t,
    fun _ _ h => Subtype.ext (Sym2.ext_iff.mpr h),?_,?_,fun v => (incidence_count A v).trans (d v)⟩
  · have h := A.sum_degrees_eq_twice_card_edges
    simp_rw [d] at h
    simp only [sum_const,card_univ,smul_eq_mul,SimpleGraph.edgeFinset,Set.toFinset_card] at h
    omega
  · intro x y
    have a {i j} (h : A.Adj i j) : Near (incidence A) i j :=
      ⟨⟨s(i,j),A.mem_edgeSet.mpr h⟩,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
    rcases c x y with h | ⟨z,l,r⟩
    · obtain ⟨w,u,v⟩ := a h
      exact ⟨x,⟨w,u,u⟩,⟨w,u,v⟩⟩
    exact ⟨z,a l,a r⟩
  intro w
  obtain ⟨⟨i,j⟩,h⟩ := Sym2.mk_surjective w.val
  exact ⟨i,show i ∈ w.val by rw [← h];exact Sym2.mem_mk_left _ _⟩

end Flags

end
end Xu
