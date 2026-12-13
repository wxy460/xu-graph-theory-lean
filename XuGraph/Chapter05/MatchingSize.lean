import XuGraph.Chapter05.Berge
import XuGraph.Chapter05.RegularMatching

namespace Xu.UGraph
open Set
noncomputable section
open scoped Classical

variable {V E : Type*} {G : UGraph V E}
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem cut_upper (G : UGraph V E) (S : Set V) :
    (G.cutFin S).card ≤ S.ncard * G.maxDegree := by
  classical
  have h := G.cut_degree_sum S.toFinset
  have a := Finset.sum_le_card_nsmul S.toFinset G.degree G.maxDegree
    (fun x _ => Finset.le_sup' G.degree (Finset.mem_univ x))
  rw [Set.coe_toFinset] at h
  rw [h,nsmul_eq_mul,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at a
  exact (Nat.le_add_right _ _).trans a

omit [Fintype V] in
theorem small_odd_part (l : G.Loopless) (p : ∀ x, ¬ G.Isolated x) {C : Set V} (o : Odd C.ncard) :
    3 ≤ C.ncard + 2*(G.cutFin C).card := by
  rcases o with ⟨_|i,h⟩
  · obtain ⟨x,rfl⟩ := ncard_eq_one.mp h
    have t : 0 < (G.incidentEdges x).card := by
      rw [G.incident_card l]
      exact Nat.pos_of_ne_zero (p _)
    obtain ⟨e,m⟩ := Finset.card_pos.mp t
    obtain ⟨y,k⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp m).2
    have b : y ≠ x := by
      intro a
      apply l e
      rw [Loop,k,Sym2.mk_isDiag_iff,a]
    have u : 0 < (G.cutFin {x}).card := Finset.card_pos.mpr
      ⟨e,G.mem_cutFin.mpr ⟨_,rfl,_,b,k⟩⟩
    omega
  omega

theorem odd_part_bounds (l : G.Loopless) (p : ∀ x, ¬ G.Isolated x) (S : Set V) :
    G.oddCount S ≤ Nat.card V - S.ncard ∧
    3*G.oddCount S ≤ Nat.card V - S.ncard + 2*(S.ncard*G.maxDegree) := by
  classical
  let L := (G.oddParts S).toFinset
  have m (C : Set V) (i : C ∈ L) : C ∈ G.oddParts S := mem_toFinset.mp i
  have size : L.card = G.oddCount S := by
    rw [odd_count_eq]
    unfold L
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have all : L.biUnion (fun C => C.toFinset) ⊆ (Sᶜ : Set V).toFinset := by
    intro x t
    obtain ⟨C,i,h⟩ := Finset.mem_biUnion.mp t
    exact mem_toFinset.mpr ((m _ i).1.outside x (mem_toFinset.mp h))
  have pair : (L : Set (Set V)).PairwiseDisjoint (fun C => C.toFinset) := by
    intro C i D j n
    exact Finset.disjoint_left.mpr fun _ u v =>
      n ((m _ i).1.same (m _ j).1 (mem_toFinset.mp u) (mem_toFinset.mp v))
  have u : ∑ C ∈ L, C.ncard ≤ Nat.card V - S.ncard := by
    have r := Finset.card_le_card all
    rw [Finset.card_biUnion pair] at r
    simpa only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,ncard_compl S] using r
  have sub : L.biUnion G.cutFin ⊆ G.cutFin S := by
    intro e t
    obtain ⟨C,i,b⟩ := Finset.mem_biUnion.mp t
    exact (m _ i).1.cut_subset b
  have pair' : (L : Set (Set V)).PairwiseDisjoint G.cutFin :=
    fun _ i _ j d => (m _ i).1.cut_disjoint (m _ j).1 d
  have b := (Finset.card_le_card sub).trans (G.cut_upper S)
  rw [Finset.card_biUnion pair'] at b
  constructor
  · have q := Finset.card_nsmul_le_sum L Set.ncard 1
      (fun C i => (ncard_pos (Set.toFinite _)).mpr (m _ i).1.ne)
    rw [nsmul_eq_mul,mul_one,size] at q
    exact q.trans u
  have a := Finset.card_nsmul_le_sum L (fun C => C.ncard + 2*(G.cutFin C).card) 3
    (fun _ i => small_odd_part l p (m _ i).2)
  rw [nsmul_eq_mul,size,mul_comm,Finset.sum_add_distrib,← Finset.mul_sum] at a
  exact a.trans (Nat.add_le_add u (Nat.mul_le_mul_left _ b))

theorem matching_size (l : G.Loopless) (p : ∀ x, ¬ G.Isolated x) :
    (G.order+G.maxDegree)/(G.maxDegree+1) ≤ G.matchNumber ∧ G.matchNumber ≤ G.order/2 := by
  classical
  obtain ⟨x⟩ := G.vertices
  have a (v : V) : 0 < G.degree v := Nat.pos_of_ne_zero (p v)
  have q (v : V) : G.degree v ≤ G.maxDegree := Finset.le_sup' G.degree (Finset.mem_univ _)
  haveI : Nonempty E := by
    obtain ⟨e,_⟩ := Finset.card_pos.mp ((G.incident_card l x).symm ▸ a x)
    exact ⟨e⟩
  obtain ⟨M,m⟩ := maximum_exists l
  rw [m.number,Nat.div_le_iff_le_mul (by omega),Nat.le_div_iff_mul_le (by decide)]
  have upper := m.1.bound
  rw [order,← Nat.card_eq_fintype_card]
  refine ⟨?_,by omega⟩
  by_cases h : 2 ≤ G.maxDegree
  · obtain ⟨S,e⟩ := m.tight
    obtain ⟨w,y⟩ := odd_part_bounds l p S
    have r := ncard_le_card S
    have s : S.ncard ≤ M.ncard := by omega
    have z := Nat.mul_le_mul_right (G.maxDegree - 2) s
    rw [Nat.mul_sub,Nat.mul_sub] at z
    have g := Nat.mul_le_mul_left S.ncard h
    have j := Nat.mul_le_mul_left M.ncard h
    rw [Nat.mul_add,mul_one]
    omega
  have r : G.Regular 1 := fun v => by have := a v;have := q v;omega
  have f : G.Factor 1 Finset.univ := r
  have d := (one_factor l).mp f
  have k := m.2 _ d.1
  have z := d.count
  rw [show G.maxDegree = 1 by have := a x;have := q x;omega]
  omega

end
end Xu.UGraph
