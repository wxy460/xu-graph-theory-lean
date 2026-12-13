import XuGraph.Chapter05.UniversalVertices
import XuGraph.Chapter05.Factors
import Mathlib.Data.Finite.Sum

namespace Xu.UGraph
open Set Sum
noncomputable section
variable {V E U : Type*} {G : UGraph V E} {M : Set E} {S : Set V} {T : Set (V ⊕ U)}
  {P : Set (E ⊕ NewEdges V U)}

def WithNew (S : Set V) (U : Type*) : Set (V ⊕ U) := inl '' S ∪ range inr

theorem with_new_left (S : Set V) (U : Type*) : inl ⁻¹' (WithNew S U) = S := by
  ext x
  simp [WithNew]

theorem with_new_card [Finite V] (S : Set V) (U : Type*) [Finite U] :
    (WithNew S U).ncard = S.ncard + Nat.card U := by
  have d : Disjoint ((inl : V → V ⊕ U) '' S) (range inr) :=
    disjoint_left.mpr (by rintro _ ⟨_,_,rfl⟩ ⟨_,h⟩;cases h)
  rw [WithNew,ncard_union_eq d ((Set.toFinite _).image _) (finite_range _),Sum.inl_injective.injOn.ncard_image,
    ncard_range_of_injective Sum.inr_injective]

theorem enlarged_perfect [Finite V] [Finite U] (l : G.Loopless)
    (p : Even (Nat.card V + Nat.card U)) :
    (∃ P, (G.enlarge U).PerfectMatching P) ↔
      ∀ S : Set V, G.oddCount S ≤ S.ncard + Nat.card U := by
  rw [tutte (enlarge_loopless l U)]
  constructor
  · intro h S
    have b := h (WithNew S U)
    rwa [enlarge_odd (T := WithNew S U) G (fun u => .inr ⟨u,rfl⟩),with_new_left S U,with_new_card S U] at b
  intro h T
  by_cases a : ∀ u : U, inr u ∈ T
  · have e : WithNew (inl ⁻¹' T) U = T := by
      refine Subset.antisymm (union_subset (image_preimage_subset _ _) (range_subset_iff.mpr a)) ?_
      rintro (x|u) t
      · exact .inl ⟨_,t,rfl⟩
      exact .inr ⟨_,rfl⟩
    have b := with_new_card (inl ⁻¹' T) U
    rw [e] at b
    rw [enlarge_odd G a,b]
    exact h _
  push Not at a
  obtain ⟨u,b⟩ := a
  have r := enlarge_small G b
  rcases T.eq_empty_or_nonempty with m|m
  · subst T
    by_contra! y
    have w := ((G.enlarge U).odd_parity ∅).mp (by exact ⟨0,by omega⟩)
    rw [ncard_empty,Nat.sub_zero,Nat.card_sum] at w
    obtain ⟨i,j⟩ := w
    obtain ⟨i',j'⟩ := p
    omega
  exact r.trans (ncard_pos (Set.toFinite _)|>.mpr m)

def Unmatched (G : UGraph V E) (M : Set E) := (G.matchedPoints M)ᶜ

theorem Matching.unmatched [Finite V] (m : G.Matching M) :
    Nat.card (G.Unmatched M) = Nat.card V - 2*M.ncard := by
  rw [Nat.card_coe_set_eq,Unmatched,ncard_compl,
    m.free.count m.1]

def mateNew (G : UGraph V E) (M : Set E) (u : G.Unmatched M) :
    E ⊕ NewEdges V (G.Unmatched M) := inr ⟨(inl u.val,u),by simp⟩

def completeWith (G : UGraph V E) (M : Set E) :=
  inl '' M ∪ range (G.mateNew M)

theorem Matching.enlarge (m : G.Matching M) :
    (G.enlarge (G.Unmatched M)).PerfectMatching (G.completeWith M) := by
  refine (perfect_at (enlarge_loopless m.1 _)).mpr ?_
  rintro (x|u)
  · by_cases t : G.Saturated M x
    · obtain ⟨e,g,i⟩ := t
      refine ⟨inl e,⟨.inl ⟨_,g,rfl⟩,(G.old_inc _ _).mpr i⟩,?_⟩
      rintro _ ⟨(⟨f,h,rfl⟩|⟨v,rfl⟩),r⟩
      · exact congrArg inl (m.free h g ((G.old_inc _ _).mp r) i)
      have w : x = v.val := by simpa [Inc,UGraph.enlarge,mateNew] using r
      exact False.elim (v.property (show G.Saturated M v.val from w ▸ ⟨e,g,i⟩))
    let v : G.Unmatched M := ⟨x,t⟩
    refine ⟨G.mateNew M v,⟨.inr ⟨_,rfl⟩,by simp [Inc,UGraph.enlarge,mateNew,v]⟩,?_⟩
    rintro _ ⟨(⟨e,h,rfl⟩|⟨w,rfl⟩),i⟩
    · exact False.elim (t ⟨_,h,(G.old_inc _ _).mp i⟩)
    exact congrArg (G.mateNew M) (Subtype.ext
      (show w.val = x by simpa [Inc,UGraph.enlarge,mateNew,eq_comm] using i))
  refine ⟨G.mateNew M u,⟨.inr ⟨_,rfl⟩,by simp [Inc,UGraph.enlarge,mateNew]⟩,?_⟩
  rintro _ ⟨(⟨e,h,rfl⟩|⟨v,rfl⟩),i⟩
  · exact False.elim (G.new_not_inc _ _ i)
  have w : u = v := by simpa [Inc,UGraph.enlarge,mateNew] using i
  exact congrArg (G.mateNew M) w.symm

theorem Matching.defect [Finite V] (m : G.Matching M) (S : Set V) :
    G.oddCount S ≤ S.ncard + (Nat.card V - 2*M.ncard) := by
  have h := m.enlarge
  have b := h.even
  rw [Nat.card_sum] at b
  have r := (enlarged_perfect m.1 b).mp ⟨_,h⟩ S
  rwa [m.unmatched] at r

end
end Xu.UGraph
