import XuGraph.Chapter05.MatchingDegree
import Mathlib.Data.Fin.VecNotation

namespace Xu

structure MatchTable (n m l : ℕ) where
  edges : Fin l → Fin n × Fin m
  chosen : Finset (Fin l)
  S : Finset (Fin n)

namespace MatchTable
open Set
variable {n m l : ℕ} (D : MatchTable n m l)

def N (A : Finset (Fin n)) :=
  (Finset.univ.filter (fun e => (D.edges e).1 ∈ A)).image (fun e => (D.edges e).2)

def covered (A : Finset (Fin n)) : Finset (Fin n ⊕ Fin m) :=
  (Finset.univ \ A).disjSum (D.N A)

def Valid :=
  D.chosen.Nonempty ∧
  (∀ e ∈ D.chosen, ∀ f ∈ D.chosen, (D.edges e).1 = (D.edges f).1 ∨
    (D.edges e).2 = (D.edges f).2 → e = f) ∧
  D.chosen.card = (D.covered D.S).card ∧ Function.Injective D.edges

instance : Decidable D.Valid := by
  unfold Valid Function.Injective
  infer_instance

variable [NeZero n]
def G : UGraph (Fin n ⊕ Fin m) (Fin l) :=
  ⟨inferInstance,fun e => s(.inl (D.edges e).1,.inr (D.edges e).2)⟩

theorem loopless : D.G.Loopless := by
  intro e
  simp [UGraph.Loop,G]

theorem simple (v : D.Valid) : D.G.Simple := by
  refine ⟨D.loopless,fun e f h => v.2.2.2 ?_⟩
  simp only [G,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_self,
    or_false] at h
  exact Prod.ext h.1 h.2

theorem matching (v : D.Valid) : D.G.Matching D.chosen := by
  refine UGraph.FreeEdges.matching ?_ D.loopless v.1
  intro e a f b x h g
  apply v.2.1 e a f b
  cases x <;> simp [UGraph.Inc,G] at h g <;> grind

theorem hits (A : Finset (Fin n)) : D.G.Hits (D.covered A) := by
  intro e
  by_cases h : (D.edges e).1 ∈ A
  · refine ⟨.inr (D.edges e).2,?_,by simp [UGraph.Inc,G]⟩
    simp only [Finset.mem_coe,covered,Finset.inr_mem_disjSum,N]
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  exact ⟨.inl (D.edges e).1,by simp [covered,h],by simp [UGraph.Inc,G]⟩

theorem optimal (v : D.Valid) :
    D.G.MaximumMatching D.chosen ∧ D.G.MinimumCover (D.covered D.S) := by
  obtain ⟨e,_⟩ := v.1
  haveI : Nonempty (Fin l) := ⟨e⟩
  refine UGraph.optimal_pair (D.matching v) ((D.hits _).cover D.loopless) ?_
  rw [ncard_coe_finset,ncard_coe_finset,v.2.2.1]

theorem perfect (v : D.Valid) : D.G.PerfectMatching D.chosen ↔ 2*D.chosen.card = n+m := by
  rw [(D.matching v).perfect_iff,ncard_coe_finset,Nat.card_eq_fintype_card,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem no_perfect (v : D.Valid) (u : 2*D.chosen.card < n+m) :
    ¬ ∃ M, D.G.PerfectMatching M := by
  rintro ⟨M,f⟩
  have a := f.count
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at a
  have b := (D.optimal v).1.2 M f.1
  rw [ncard_coe_finset] at b
  omega

theorem neighbor_set (A : Finset (Fin n)) :
    D.G.neighbors (Sum.inl '' (A : Set (Fin n))) =
    Sum.inr '' ((D.N A) : Set (Fin m)) := by
  ext y
  constructor
  · rintro ⟨_,_,⟨i,h,rfl⟩,e,t⟩
    simp [G] at t
    exact ⟨_,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.1.symm ▸ h⟩,rfl⟩,t.2⟩
  rintro ⟨j,h,rfl⟩
  obtain ⟨e,g,rfl⟩ := Finset.mem_image.mp h
  exact ⟨by simp,_,⟨_,(Finset.mem_filter.mp g).2,rfl⟩,e,rfl⟩

variable [NeZero m]

def B : D.G.Sides where
  X := range Sum.inl
  Y := range Sum.inr
  xne := range_nonempty _
  yne := range_nonempty _
  apart := disjoint_left.mpr (by rintro _ ⟨_,rfl⟩ ⟨_,h⟩;cases h)
  total := by rintro (x|y);exact .inl ⟨_,rfl⟩;exact .inr ⟨_,rfl⟩
  cross := fun e => ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩

theorem paths (v : D.Valid) :
    Chain.zeta D.B.network.step UGraph.Sides.start UGraph.Sides.stop = D.chosen.card ∧
    Chain.kappa D.B.network.step UGraph.Sides.start UGraph.Sides.stop = D.chosen.card := by
  obtain ⟨M,T,a,b,c,i,j⟩ := D.B.from_menger
  have h := (D.matching v).free.weak b
  have g := a.weak (D.hits D.S)
  rw [ncard_coe_finset] at h g
  have u := v.2.2.1
  rw [← i,← j]
  omega

end MatchTable
end Xu
