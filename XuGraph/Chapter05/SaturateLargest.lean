import XuGraph.Chapter05.AlternatingSets
import XuGraph.Chapter01.Extrema

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {M : Set E} {x y : V} {S : Set V}

def peak (G : UGraph V E) := {x | G.degree x = G.maxDegree}

def PeakMatching (G : UGraph V E) (M : Set E) :=
  G.MaximumMatching M ∧ G.Saturates M G.peak

theorem degree_top (G : UGraph V E) (v : V) : G.degree v ≤ G.maxDegree :=
  Finset.le_sup' G.degree (Finset.mem_univ v)

theorem peak_pos [Nonempty E] (G : UGraph V E) : 0 < G.maxDegree := by
  have d := G.average_bounds.2
  have t : 0 < G.size := Fintype.card_pos
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at d
  omega

namespace Sides
variable (B : G.Sides)

theorem left_total (s : S ⊆ B.X) :
    (∑ v ∈ S.toFinset, G.degree v) = (Finset.univ.filter (fun e => B.L e ∈ S)).card := by
  have k (v : V) (t : v ∈ S.toFinset) :
      G.degree v = (Finset.univ.filter (fun e => B.L e = v)).card := by
    rw [degree,Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro e _
    have d := B.diff (s (mem_toFinset.mp t)) (B.right e)
    simp [B.ends,multiplicity,d.symm]
  rw [Finset.sum_congr rfl k,Finset.sum_card_fiberwise_eq_card_filter Finset.univ S.toFinset B.L]
  simp

theorem right_total (s : S ⊆ B.Y) :
    (∑ v ∈ S.toFinset, G.degree v) = (Finset.univ.filter (fun e => B.R e ∈ S)).card := by
  have k (v : V) (t : v ∈ S.toFinset) :
      G.degree v = (Finset.univ.filter (fun e => B.R e = v)).card := by
    rw [degree,Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro e _
    have d := B.diff (B.left e) (s (mem_toFinset.mp t))
    simp [B.ends,multiplicity,d]
  rw [Finset.sum_congr rfl k,Finset.sum_card_fiberwise_eq_card_filter Finset.univ S.toFinset B.R]
  simp

theorem neighborhood_total (s : S ⊆ B.X) :
    (∑ v ∈ S.toFinset, G.degree v) ≤ ∑ v ∈ (G.neighbors S).toFinset, G.degree v := by
  rw [B.left_total s,B.right_total (B.neighbors_Y s)]
  refine Finset.card_le_card ?_
  intro e a
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.neighbor s
    (Finset.mem_filter.mp a).2 ⟨e,B.ends e⟩⟩

theorem peak_hall [Nonempty E] (s : S ⊆ B.X) (t : S ⊆ G.peak) :
    S.ncard ≤ (G.neighbors S).ncard := by
  have r := B.neighborhood_total s
  have k := r.trans (Finset.sum_le_card_nsmul _ _ G.maxDegree
    (fun v _ => G.degree_top v))
  have a := Finset.card_nsmul_le_sum S.toFinset G.degree G.maxDegree
    (fun v u => (show G.degree v = G.maxDegree from t (mem_toFinset.mp u)).ge)
  have w := a.trans k
  rw [nsmul_eq_mul,nsmul_eq_mul,← ncard_eq_toFinset_card',← ncard_eq_toFinset_card'] at w
  exact Nat.le_of_mul_le_mul_right w G.peak_pos

def BestPeak (G : UGraph V E) (M : Set E) :=
  G.MaximumMatching M ∧ ∀ N, G.MaximumMatching N →
  (G.peak ∩ G.matchedPoints N).ncard ≤ (G.peak ∩ G.matchedPoints M).ncard

theorem improve_peak (h : G.MaximumMatching M) (i : x ∈ B.X) (k : x ∈ G.peak)
    (u : G.Unsaturated M x) :
    ∃ N, G.MaximumMatching N ∧ (G.peak ∩ G.matchedPoints M) ⊂ (G.peak ∩ G.matchedPoints N) := by
  obtain ⟨e,_⟩ := h.1.2.1
  letI : Nonempty E := ⟨e⟩
  have d : Blocked (G := G) M x := fun ⟨_,p,t⟩ => h.no_augmentation ⟨_,_,p,t⟩
  obtain ⟨w,r⟩ := (B.blocked_count i u h.1.free).mp d
  have v : ¬ B.Xfrom M x ⊆ G.peak := by
    intro a
    have le := B.peak_hall (S := B.Xfrom M x) (fun _ g => g.2) a
    rw [← w] at le
    omega
  obtain ⟨y,j,t⟩ := not_subset.mp v
  obtain ⟨p,b,g⟩ := B.even_path i j
  obtain ⟨m,count,s⟩ := g.move (p.simple_path (ends := G.ends) (fun _ _ _ z => z) b).1
    B.no_loops h.1.free u (fun q => t (q ▸ k))
  have a := (ncard_pos (Set.toFinite M)).mpr h.1.2.1
  refine ⟨_,⟨m.matching B.no_loops ((ncard_pos (Set.toFinite _)).mp (by omega)),
    fun _ l => (h.2 _ l).trans_eq count.symm⟩,?_⟩
  rw [s]
  refine ⟨?_,fun i => u (i (show x ∈ _ from ⟨k,mem_insert _ _⟩)).2⟩
  rintro v ⟨j,z⟩
  exact ⟨j,mem_insert_of_mem _ ⟨z,fun q => t ((mem_singleton_iff.mp q) ▸ j)⟩⟩

include B in
theorem best_peak (h : BestPeak G M) : G.PeakMatching M := by
  refine ⟨h.1,fun v r => ?_⟩
  by_contra u
  have aux (C : G.Sides) (i : v ∈ C.X) : False := by
    obtain ⟨_,j,g⟩ := C.improve_peak h.1 i r u
    exact (ncard_lt_ncard g).not_ge (h.2 _ j)
  exact (B.total v).elim (aux B) (aux B.flip)

include B in
theorem peak_exists [Nonempty E] : ∃ M, G.PeakMatching M := by
  obtain ⟨M,h⟩ := maximum_exists B.no_loops
  let s := {N | G.MaximumMatching N}
  obtain ⟨N,i,t⟩ := (Set.toFinite s).exists_maximalFor
    (fun A => (G.peak ∩ G.matchedPoints A).ncard) _ ⟨M,h⟩
  exact ⟨N,B.best_peak ⟨i,fun A j => le_of_not_gt fun g => g.not_ge (t j g.le)⟩⟩

end Sides
end
end Xu.UGraph
