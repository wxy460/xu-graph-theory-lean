import XuGraph.Chapter01.BlockSets

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {S A B : Set V} {x : V}

theorem joined_side (h : G.Joined S) (sub : A ⊆ S)
    (closed : ∀ a ∈ A, ∀ b ∈ S, b ∉ A → G.Adj a b → a = x) : G.Joined A := by
  classical
  intro P stable u hu v hv pu
  let Q (z : V) := if z ∈ A then P z else P x
  have ok : G.StableOn S Q := by
    intro a ha b hb adj
    by_cases l : a ∈ A <;> by_cases r : b ∈ A
    · simpa [Q,l,r] using stable a l b r adj
    · simp only [Q,if_neg r,ite_self,closed a l b hb r adj]
    · simp only [Q,if_neg l,ite_self,closed b r a ha l (G.adj_symm adj)]
    · simp [Q,l,r]
  have := h Q ok u (sub hu) v (sub hv)
  simpa [Q,hu,hv,pu] using this

theorem split_joined (h : G.Joined S) (ne : S.Nonempty) (bad : ¬G.Robust S) :
    ∃ A B : Set V, ∃ x : V, G.Joined A ∧ G.Joined B ∧ A ⊂ S ∧ B ⊂ S ∧
      A ∪ B = S ∧ A ∩ B = {x} ∧
      ∀ T ⊆ S, G.Robust T → T ⊆ A ∨ T ⊆ B := by
  classical
  have split : ¬∀ x, G.Joined (S \ {x}) := fun r => bad ⟨ne,h,r⟩
  unfold Joined at split
  push Not at split
  obtain ⟨x,P,stable,u,hu,v,hv,pu,pv⟩ := split
  have hx : x ∈ S := by
    by_contra nx
    have eq : S \ {x} = S := by ext w; by_cases a : w = x <;> simp [a,nx]
    rw [eq] at stable
    exact pv (h P stable u hu.1 v hv.1 pu)
  let L := {a | a ∈ S ∧ (a = x ∨ P a)}
  let R := {a | a ∈ S ∧ (a = x ∨ ¬P a)}
  have ls : L ⊆ S := fun _ ha => ha.1
  have rs : R ⊆ S := fun _ ha => ha.1
  have ml : x ∈ L := ⟨hx,.inl rfl⟩
  have mr : x ∈ R := ⟨hx,.inl rfl⟩
  have l : G.Joined L := by
    apply G.joined_side (x := x) h ls
    intro a ha b hb nb adj
    by_contra na
    have nx : b ≠ x := fun eq => nb (eq.symm ▸ ml)
    exact nb ⟨hb,.inr ((stable a ⟨ha.1,na⟩ b ⟨hb,nx⟩ adj).mp (ha.2.resolve_left na))⟩
  have r : G.Joined R := by
    apply G.joined_side (x := x) h rs
    intro a ha b hb nb adj
    by_contra na
    have nx : b ≠ x := fun eq => nb (eq.symm ▸ mr)
    exact nb ⟨hb,.inr (fun pb => ha.2.resolve_left na
      ((stable a ⟨ha.1,na⟩ b ⟨hb,nx⟩ adj).mpr pb))⟩
  refine ⟨L,R,x,l,r,⟨ls,fun sub => pv ((sub hv.1).2.resolve_left hv.2)⟩,
    ⟨rs,fun sub => (sub hu.1).2.resolve_left hu.2 pu⟩,?_,?_,?_⟩
  · refine Set.Subset.antisymm (Set.union_subset ls rs) ?_
    intro a ha
    by_cases pa : P a
    · exact .inl ⟨ha,.inr pa⟩
    exact .inr ⟨ha,.inr pa⟩
  · apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (show x ∈ L ∩ R from ⟨ml,mr⟩))
    intro a ha
    exact show a = x from by_contra fun an =>
      (ha.2.2.resolve_left an) (ha.1.2.resolve_left an)
  · intro T sub robust
    have st : G.StableOn (T \ {x}) P := fun a ha b hb =>
      stable a ⟨sub ha.1,ha.2⟩ b ⟨sub hb.1,hb.2⟩
    by_cases pos : ∃ a ∈ T \ {x}, P a
    · obtain ⟨a,ha,pa⟩ := pos
      left
      intro b hb
      exact ⟨sub hb,or_iff_not_imp_left.mpr fun n =>
        robust.2.2 x P st a ha b ⟨hb,n⟩ pa⟩
    right
    intro b hb
    exact ⟨sub hb,or_iff_not_imp_left.mpr fun n pb => pos ⟨b,⟨hb,n⟩,pb⟩⟩

open scoped Classical
variable [Fintype V]

noncomputable def majorBlocks (S : Set V) :=
  univ.filter (fun A : Set V => G.MaximalIn S A ∧ 1 < A.ncard)

theorem major_mem : A ∈ G.majorBlocks S ↔ G.MaximalIn S A ∧ 1 < A.ncard := by
  simp [majorBlocks]

theorem major_split (ls : A ⊆ S) (rs : B ⊆ S) (share : A ∩ B = {x})
    (sides : ∀ T ⊆ S, G.Robust T → T ⊆ A ∨ T ⊆ B) :
    G.majorBlocks S = G.majorBlocks A ∪ G.majorBlocks B ∧
    Disjoint (G.majorBlocks A) (G.majorBlocks B) := by
  have not_both {T : Set V} (big : 1 < T.ncard) (l : T ⊆ A) (r : T ⊆ B) : False := by
    have le := Set.ncard_le_ncard (Set.subset_inter l r)
    rw [share,Set.ncard_singleton] at le
    exact (not_le.mpr big) le
  refine ⟨?_,Finset.disjoint_left.mpr fun T l r =>
    not_both ((G.major_mem.mp l).2) ((G.major_mem.mp l).1.1) ((G.major_mem.mp r).1.1)⟩
  ext T
  rw [mem_union,G.major_mem,G.major_mem,G.major_mem]
  constructor
  · rintro ⟨⟨sub,rob,mx⟩,big⟩
    rcases sides T sub rob with l|r
    · exact .inl ⟨⟨l,rob,fun U h => mx U (h.trans ls)⟩,big⟩
    exact .inr ⟨⟨r,rob,fun U h => mx U (h.trans rs)⟩,big⟩
  · rintro (⟨⟨l,rob,mx⟩,big⟩|⟨⟨r,rob,mx⟩,big⟩)
    · refine ⟨⟨l.trans ls,rob,fun U hs ru tu => ?_⟩,big⟩
      exact mx U ((sides U hs ru).resolve_right (fun h => not_both big l (tu.trans h))) ru tu
    · refine ⟨⟨r.trans rs,rob,fun U hs ru tu => ?_⟩,big⟩
      exact mx U ((sides U hs ru).resolve_left (fun h => not_both big (tu.trans h) r)) ru tu

theorem joined_block_sum (S : Set V) (h : G.Joined S) (ne : S.Nonempty) :
    (∑ A ∈ G.majorBlocks S, (A.ncard - 1)) + 1 = S.ncard := by
  classical
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf with
  | h S ih =>
    by_cases all : G.Robust S
    · have uniq : ∀ A ∈ G.majorBlocks S, A = S := by
        intro A ha
        obtain ⟨⟨sub,_,mx⟩,_⟩ := G.major_mem.mp ha
        exact Set.Subset.antisymm sub (mx S Set.Subset.rfl all sub)
      have pos := (Set.ncard_pos (Set.toFinite S)).mpr ne
      by_cases size : 1 < S.ncard
      · have mem : S ∈ G.majorBlocks S := G.major_mem.mpr
          ⟨⟨Set.Subset.rfl,all,fun _ su _ _ => su⟩,size⟩
        have eq : G.majorBlocks S = {S} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨mem,uniq⟩
        rw [eq,sum_singleton]
        omega
      · have none : G.majorBlocks S = ∅ := by
          apply eq_empty_of_forall_notMem
          intro A ha
          obtain rfl := uniq A ha
          exact size (G.major_mem.mp ha).2
        rw [none,sum_empty]; omega
    obtain ⟨A,B,x,ja,jb,as,bs,un,inter,sides⟩ := G.split_joined h ne all
    have mem : x ∈ A ∩ B := by rw [inter];exact rfl
    have a := ih A (Set.ncard_lt_ncard as) ja ⟨x,mem.1⟩
    have b := ih B (Set.ncard_lt_ncard bs) jb ⟨x,mem.2⟩
    have size := Set.ncard_union_add_ncard_inter A B
    rw [un,inter,Set.ncard_singleton] at size
    obtain ⟨eq,dis⟩ := G.major_split as.1 bs.1 inter sides
    rw [eq,sum_union dis]
    omega

end Xu.UGraph
