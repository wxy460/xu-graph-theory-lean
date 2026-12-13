import XuGraph.Chapter06.FlowFork
import XuGraph.Chapter06.FlowTransfer

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}

def Multiple (D : DGraph V E) (I : Finset E) :=
  ∀ ⦃S i⦄, ¬ Single D I S i

theorem Multiple.two (m : Multiple D I) (u : x ∈ S) (v : y ∉ S) (l : Link D I x y) :
    ∃ i ∈ I, Cross D S i ∧ ∃ j ∈ I, Cross D S j ∧ j ≠ i := by
  have n : ∃ i ∈ I, Cross D S i := by
    by_contra! h
    exact v (l _ (fun e t => not_not.mp (h _ t)) u)
  obtain ⟨i,t,r⟩ := n
  refine ⟨i,t,r,?_⟩
  by_contra! a
  exact m ⟨t,r,a⟩

theorem Multiple.fork [DecidableEq E] [Fintype V] (m : Multiple D I) (n : u ≠ x) (l : Link D I u x) :
    ∃ P ⊆ I, Link D P u x ∧ Link D (I \ P) u x := by
  classical
  obtain ⟨P,b,Q,f,a,p,q⟩ := Six.fork n (Link.refl (x := x) (D := D) (I := I))
    (fun _ r s _ => m.two r s l)
  exact ⟨P,b,p.elim id id,(q.elim id id).mono fun i h =>
    mem_sdiff.mpr ⟨f h,disjoint_left.mp a.symm h⟩⟩

def Tight (D : DGraph V E) (I : Finset E) (x y : V) :=
  Link D I x y ∧ ∀ ⦃J⦄, J ⊆ I → Link D J x y → I ⊆ J

theorem Link.tight (h : Link D I x y) : ∃ P ⊆ I, Tight D P x y := by
  classical
  let C := I.powerset.filter fun P => Link D P x y
  obtain ⟨P,a,b⟩ := C.exists_min_image card ⟨I,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨m,l⟩ := mem_filter.mp a
  have s := mem_powerset.mp m
  refine ⟨P,s,l,fun J t w => ?_⟩
  have e := eq_of_subset_of_card_le t
    (b J (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans t s),w⟩))
  exact e ▸ Subset.refl _

theorem Tight.hit (t : Tight D I x y) (c : Closed D I S) (a : x ∈ S)
    (i : E) (m : i ∈ I) : D.tail i ∈ S ∧ D.head i ∈ S := by
  classical
  let J := I.filter fun j => D.tail j ∈ S
  have h : Link D J x y := by
    intro T d n
    have e : Closed D I (S ∩ T) := by
      intro j b
      by_cases s : D.tail j ∈ S
      · exact and_congr (c _ b) (d _ (mem_filter.mpr ⟨b,s⟩))
      have k := (c j b).not.mp s
      simp [k,s]
    exact (t.1 _ e ⟨a,n⟩).2
  have b := (mem_filter.mp (t.2 (filter_subset _ _) h m)).2
  exact ⟨b,(c i m).mp b⟩

theorem Tight.link (h : Tight D I x y) (m : u ∈ Touched D I) : Link D I x u := by
  obtain ⟨j,a,rfl|rfl⟩ := m
  · exact (h.hit closed_comp mem_comp _ a).1
  exact (h.hit closed_comp mem_comp _ a).2

theorem Tight.no_single (h : Tight D I x y) (p : x ∉ S) (q : y ∉ S)
    (s : Single D I S i) : False := by
  classical
  suffices t : Link D (I.erase i) x y from
    (notMem_erase i I) (h.2 (erase_subset _ _) t s.1)
  intro T a b
  by_cases c : D.tail i ∈ T ↔ D.head i ∈ T
  · apply h.1 _ _ b
    intro j m
    by_cases n : j = i
    · exact n.symm ▸ c
    exact a _ (mem_erase.mpr ⟨n,m⟩)
  let M := {v | (v ∈ S ↔ v ∉ T)}
  have d : Closed D I M := by
    intro j m
    change (_ ↔ _ ∉ T) ↔ (_ ↔ _ ∉ T)
    by_cases n : j = i
    · subst j
      have w := s.2.1
      unfold Cross at w
      tauto
    have l := mem_erase.mpr ⟨n,m⟩
    rw [s.closed j l,a _ l]
  have e : x ∈ M := iff_of_false p (not_not.mpr b)
  have f : y ∈ S ↔ y ∉ T := h.1 _ d e
  exact not_not.mp (mt f.mpr q)

theorem Tight.transfer_ne [Fintype E] [Fintype V] [DecidableEq V]
    [AddCommGroup A] {p : E → A} {b : A} (h : Tight D I x y)
    (l : Live I p) (e : bd D p = pulse x y b) (n : b ≠ 0) (m : i ∈ I) : p i ≠ 0 := by
  classical
  intro a
  have v : Live (I.erase i) p := by
    intro j t
    by_cases k : j = i
    · exact k.symm ▸ a
    exact l (fun w => t (mem_erase.mpr ⟨k,w⟩))
  exact notMem_erase i I (h.2 (erase_subset _ _) (link_of_transfer v e n) m)

end DGraph.Six

end
end Xu
