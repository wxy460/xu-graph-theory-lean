import XuGraph.Chapter05.Christofides
import XuGraph.Chapter05.Factors

namespace Xu.Salesman
open Finset
variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W}
    {s : Finset V} {A : Finset E} {M : List (V × V)} [DecidableEq V]

def MatchingOn (G : UGraph V E) (s : Finset V) (A : Finset E) :=
  ∀ x, G.degreeOn A x = if x ∈ s then 1 else 0

theorem matching_iff (h : G.Loopless) (n : s.Nonempty) : MatchingOn G s A ↔
    G.Matching (A : Set E) ∧ G.matchedPoints A = (s : Set V) := by
  classical
  have b (x : V) : G.degreeOn A x = (A.filter fun e => G.Inc e x).card := by
    simp only [UGraph.degreeOn,G.mult_inc h,card_filter]
  have p (x : V) : x ∈ G.matchedPoints A ↔ 0 < G.degreeOn A x := by
    rw [b,card_pos]
    simp only [UGraph.matchedPoints,Set.mem_setOf_eq,UGraph.Saturated,Finset.Nonempty,
      mem_filter,mem_coe]
  constructor
  · intro t
    have k : G.matchedPoints A = (s : Set V) := by
      ext x
      rw [p,t x,mem_coe]
      by_cases j : x ∈ s <;> simp [j]
    obtain ⟨x,u⟩ := n
    obtain ⟨e,a,_⟩ := show G.Saturated A x from
      (show x ∈ G.matchedPoints A from k.symm ▸ show x ∈ (s : Set V) from u)
    refine ⟨UGraph.FreeEdges.matching ?_ h ⟨e,a⟩,k⟩
    intro i r j q v g f
    have l : (A.filter fun e => G.Inc e v).card ≤ 1 := by rw [← b,t v];split <;> omega
    exact card_le_one.mp l _ (mem_filter.mpr ⟨r,g⟩) _ (mem_filter.mpr ⟨q,f⟩)
  rintro ⟨m,k⟩ x
  have c := p x
  rw [k,mem_coe] at c
  have l : G.degreeOn A x ≤ 1 := by
    rw [b,card_le_one]
    intro i a j e
    obtain ⟨a,f⟩ := mem_filter.mp a
    obtain ⟨e,g⟩ := mem_filter.mp e
    exact m.free a e f g
  split
  · have := c.mp ‹_›
    omega
  have := mt c.mpr ‹_›
  omega

omit [DecidableEq V] in
theorem pair_map_sum [AddCommMonoid W] (M : List (V × V)) (f : V × V → W) :
    (M.map f).sum = ∑ i, f (M.get i) := by
  conv => lhs; rw [← List.ofFn_get M,List.map_ofFn,List.sum_ofFn]
  rfl

theorem pairs_iff (v : Nonempty V) :
    Pairs s M ↔ ∀ x, (pairGraph v M).degree x = if x ∈ s then 1 else 0 := by
  simp only [Pairs,List.perm_iff_count,(nodup_toList s).count,pair_degree]
  simp

theorem Pairs.simple (v : Nonempty V) (h : Pairs s M) :
    (pairGraph v M).Simple := by
  classical
  let H := pairGraph v M
  have b (x) : H.degree x ≤ 1 := by rw [(pairs_iff v).mp h x];split <;> omega
  have l : H.Loopless := by
    intro i e
    obtain ⟨⟨a,b'⟩,t⟩ := Sym2.mk_surjective (H.ends i)
    change s(a,b') = H.ends i at t
    rw [UGraph.Loop,← t,Sym2.mk_isDiag_iff] at e
    subst b'
    have z := (single_le_sum (f := fun j => UGraph.multiplicity a (H.ends j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (b a)
    rw [← t,UGraph.loop_multiplicity] at z
    omega
  refine ⟨l,?_⟩
  intro i j t
  obtain ⟨⟨a,b'⟩,u⟩ := Sym2.mk_surjective (H.ends i)
  change s(a,b') = H.ends i at u
  have z := b a
  simp only [UGraph.degree,H.mult_inc l,← card_filter] at z
  apply card_le_one.mp z
  · exact mem_filter.mpr ⟨mem_univ _,by rw [UGraph.Inc,← u];simp⟩
  · change H.ends i = H.ends j at t
    exact mem_filter.mpr ⟨mem_univ _,by rw [UGraph.Inc,← t,← u];simp⟩

variable [AddCommMonoid W]

theorem Pairs.to_edges (c : G.Complete) (k : Represents G w d) (h : Pairs s M) :
    ∃ A, MatchingOn G s A ∧ A.sum w = pairCost d M := by
  classical
  have a := h.simple G.vertices
  have e (i : Fin M.length) : ∃ u, G.ends u = s((M.get i).1,(M.get i).2) :=
    c.2 _ _ fun t => a.1 i (Sym2.mk_isDiag_iff.mpr t)
  choose f q using e
  have inj : Function.Injective f := fun i j t => a.2
    ((q i).symm.trans ((congrArg G.ends t).trans (q j)))
  refine ⟨univ.image f,fun x => ?_,?_⟩
  · rw [UGraph.degreeOn,sum_image inj.injOn,← (pairs_iff G.vertices).mp h x,UGraph.degree]
    exact sum_congr rfl fun i _ => congrArg (UGraph.multiplicity x) (q i)
  rw [sum_image inj.injOn,← pair_sum]
  exact sum_congr rfl fun i _ => k _ _ _ (q i)

theorem MatchingOn.to_pairs (k : Represents G w d) (h : MatchingOn G s A) :
    ∃ M, Pairs s M ∧ pairCost d M = A.sum w := by
  classical
  let f := fun e => (G.ends e).out
  have q (e) : s((f e).1,(f e).2) = G.ends e := (G.ends e).out_eq
  refine ⟨A.toList.map f,(pairs_iff G.vertices).mpr fun x => ?_,?_⟩
  · let g : V × V → ℕ := fun p => UGraph.multiplicity x s(p.1,p.2)
    change (∑ i, g ((A.toList.map f).get i)) = _
    rw [← pair_map_sum,List.map_map,← List.sum_toFinset _ (nodup_toList A),toList_toFinset,
      ← h x,UGraph.degreeOn]
    exact sum_congr rfl fun e _ => congrArg (UGraph.multiplicity x) (q e)
  rw [pairCost,List.map_map,← List.sum_toFinset _ (nodup_toList A),toList_toFinset]
  exact sum_congr rfl fun e _ => (k e _ _ (q e).symm).symm

theorem BestPairs.minimum [LinearOrder W] (c : G.Complete) (k : Represents G w d)
    (b : BestPairs d s M) (n : s.Nonempty) :
    ∃ A : Finset E, G.Matching A ∧ G.matchedPoints A = (s : Set V) ∧
      A.sum w = pairCost d M ∧ ∀ B : Finset E, G.Matching B →
        G.matchedPoints B = (s : Set V) → A.sum w ≤ B.sum w := by
  obtain ⟨A,a,t⟩ := b.1.to_edges c k
  obtain ⟨h,r⟩ := (matching_iff c.1.1 n).mp a
  refine ⟨A,h,r,t,fun B p q => ?_⟩
  obtain ⟨N,m,z⟩ := MatchingOn.to_pairs k ((matching_iff c.1.1 n).mpr ⟨p,q⟩)
  exact t.trans_le ((b.2 _ m).trans_eq z)

end Xu.Salesman
