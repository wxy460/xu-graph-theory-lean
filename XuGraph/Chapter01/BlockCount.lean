import XuGraph.Chapter01.BlockSplit

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E)

def fiber (q : Quotient G.related) := {x | Quotient.mk G.related x = q}

theorem fiber_nonempty (q : Quotient G.related) : (G.fiber q).Nonempty :=
  Quotient.mk_surjective q

theorem fiber_joined (q : Quotient G.related) : G.Joined (G.fiber q) := by
  intro P stable x hx y hy px
  have path : Relation.ReflTransGen G.Adj x y := Quotient.exact
    ((show Quotient.mk G.related x = q from hx).trans (Eq.symm hy))
  clear hy
  induction path with
  | refl => exact px
  | @tail u v hu a ih =>
    have hu' : u ∈ G.fiber q := (Quotient.sound (s := G.related) hu).symm.trans hx
    have hv' : v ∈ G.fiber q :=
      (Quotient.sound (s := G.related) (Relation.ReflTransGen.single a)).symm.trans hu'
    exact (stable _ hu' _ hv' a).mp ih

theorem joined_in_fiber {S : Set V} (h : G.Joined S) (x : V) (hx : x ∈ S) :
    S ⊆ G.fiber (Quotient.mk G.related x) := by
  intro y hy
  apply h (fun z => Quotient.mk G.related z = Quotient.mk G.related x) _ x hx y hy rfl
  intro a _ b _ adj
  dsimp only
  rw [Quotient.sound (s := G.related) (Relation.ReflTransGen.single adj)]


noncomputable def home (A : Set V) : Quotient G.related :=
  Quotient.mk G.related (if h : A.Nonempty then h.choose else G.vertices.some)

theorem home_eq {A : Set V} (ha : A.Nonempty) {x : V} (hx : x ∈ A) (j : G.Joined A) :
    G.home A = Quotient.mk G.related x := by
  rw [home,dif_pos ha]
  exact G.joined_in_fiber j x hx ha.choose_spec

variable [Fintype V]

theorem major_fiber (q : Quotient G.related) : G.majorBlocks (G.fiber q) =
    (G.majorBlocks Set.univ).filter (fun A => G.home A = q) := by
  ext A
  rw [mem_filter,G.major_mem,G.major_mem]
  constructor
  · rintro ⟨⟨sub,ra,mx⟩,size⟩
    obtain ⟨x,hx⟩ := ra.1
    refine ⟨⟨⟨Set.subset_univ _,ra,?_⟩,size⟩,(G.home_eq ra.1 hx ra.2.1).trans (sub hx)⟩
    intro B _ rb ab
    apply mx B _ rb ab
    have s := G.joined_in_fiber rb.2.1 x (ab hx)
    rwa [show Quotient.mk G.related x = q from sub hx] at s
  · rintro ⟨⟨⟨_,ra,mx⟩,size⟩,eq⟩
    obtain ⟨x,hx⟩ := ra.1
    rw [G.home_eq ra.1 hx ra.2.1] at eq
    refine ⟨⟨?_,ra,fun B _ => mx B (Set.subset_univ _)⟩,size⟩
    rw [← eq]
    exact G.joined_in_fiber ra.2.1 x hx

theorem major_sum : (∑ A ∈ G.majorBlocks Set.univ, (A.ncard - 1)) + G.components = G.order := by
  have eq (q : Quotient G.related) := G.joined_block_sum _ (G.fiber_joined q) (G.fiber_nonempty q)
  have total : ∑ q, (G.fiber q).ncard = Fintype.card V := by
    have size (q : Quotient G.related) :
        (G.fiber q).ncard = #{x | Quotient.mk G.related x = q} := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext x; simp [fiber]
    simp_rw [size]
    simp [sum_card_fiberwise_eq_card_filter]
  have sum := sum_congr (s₁ := univ) rfl (fun q _ => eq q)
  simp_rw [major_fiber] at sum
  rw [sum_add_distrib,sum_fiberwise,sum_const,card_univ,smul_eq_mul,mul_one,total] at sum
  simpa only [components,Nat.card_eq_fintype_card,order] using sum

noncomputable def blockSets : Finset (Set V) := univ.filter (G.MaximalIn Set.univ)

noncomputable def blockCount := #(G.blockSets)

noncomputable def blocksAt (x : V) := #(G.blockSets.filter (fun A => x ∈ A))

theorem block_mem {A : Set V} : A ∈ G.blockSets ↔ G.MaximalIn Set.univ A := by simp [blockSets]

theorem at_least_one (x : V) : 1 ≤ G.blocksAt x := by
  let choices := univ.filter (fun A : Set V => G.Robust A ∧ x ∈ A)
  have mem (A : Set V) : A ∈ choices ↔ G.Robust A ∧ x ∈ A := by simp [choices]
  have sing {T : Set V} (sub : T ⊆ {x}) : G.Joined T := by
    intro P _ a ha b hb pa
    have he : a = b := (show a = x from sub ha).trans (Eq.symm (sub hb))
    exact he ▸ pa
  have one : ({x} : Set V) ∈ choices := (mem _).mpr
    ⟨⟨Set.singleton_nonempty _,sing Set.Subset.rfl,fun _ => sing Set.diff_subset⟩,rfl⟩
  obtain ⟨A,ha,largest⟩ := choices.exists_max_image Set.ncard ⟨_,one⟩
  obtain ⟨rob,hx⟩ := (mem A).mp ha
  refine Finset.card_pos.mpr ⟨A,mem_filter.mpr ⟨G.block_mem.mpr ⟨Set.subset_univ _,rob,?_⟩,hx⟩⟩
  intro B _ rb ab
  by_contra no
  have gt := Set.ncard_lt_ncard (show A ⊂ B from ⟨ab,no⟩)
  exact (not_lt_of_ge (largest B ((mem B).mpr ⟨rb,ab hx⟩))) gt

theorem count_incidence : ∑ x, G.blocksAt x = ∑ A ∈ G.blockSets, A.ncard := by
  unfold blocksAt
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun A _ => ?_)
  rw [← card_filter,Set.ncard_eq_toFinset_card']
  congr 1
  ext; simp

theorem block_sum : (∑ A ∈ G.blockSets, (A.ncard-1)) + G.components = G.order := by
  have sub : G.majorBlocks Set.univ ⊆ G.blockSets :=
    fun _ h => G.block_mem.mpr (G.major_mem.mp h).1
  rw [← G.major_sum]
  congr 1
  symm
  apply sum_subset sub
  intro A ha no
  have : A.ncard ≤ 1 := le_of_not_gt fun gt => no (G.major_mem.mpr ⟨G.block_mem.mp ha,gt⟩)
  omega

theorem block_identity : G.blockCount = G.components + ∑ x, (G.blocksAt x - 1) := by
  have incidence := G.count_incidence
  have left : ∑ x, ((G.blocksAt x - 1) + 1) = ∑ x, G.blocksAt x :=
    sum_congr rfl fun x _ => Nat.sub_add_cancel (G.at_least_one x)
  have right : ∑ A ∈ G.blockSets, ((A.ncard - 1) + 1) = ∑ A ∈ G.blockSets, A.ncard :=
    sum_congr rfl fun A ha => Nat.sub_add_cancel
      ((Set.ncard_pos (Set.toFinite A)).mpr (G.block_mem.mp ha).2.1.1)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at left
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at right
  have := G.block_sum
  unfold order at this
  unfold blockCount
  omega

end Xu.UGraph
