import XuGraph.Chapter05.TutteInduction
import XuGraph.Chapter05.Factors

namespace Xu.Figure54
open UGraph Set Sum
abbrev I := Fin 3
abbrev V := I ⊕ I × I
abbrev E := I × I × Option I
def U : Set V := range inl
def C (i : I) : Set V := range fun t => inr (i,t)

def ends : E → V × V
  | (i,j,none) => (inr (i,j+1),inr (i,j+2))
  | (i,j,some x) => (inl x,inr (i,j))

def G : UGraph V E := ⟨inferInstance,fun e => s((ends e).1,(ends e).2)⟩

def choice (s t : I → I) (i : I) (u : Bool) : E :=
  (i,t i,if u then some (s i) else none)
def picked (s t : I → I) : Set E := {e | ∃ i u, e = choice s t i u}

theorem no_loop : G.Loopless := by unfold Loopless Loop;decide +kernel

theorem inc_left (e : E) (x : I) : G.Inc e (inl x) ↔ e.2.2 = some x := by
  rcases e with ⟨i,j,_|u⟩ <;> simp [Inc,G,ends,eq_comm]

theorem inc_right (e : E) (i j : I) : G.Inc e (inr (i,j)) ↔
    e.1 = i ∧ (e.2.2 = none ↔ e.2.1 ≠ j) := by
  revert e i j
  unfold Inc
  decide +kernel

theorem perfect (s t : I → I) (h : Function.Bijective s) : G.PerfectMatching (picked s t) := by
  rw [perfect_at no_loop]
  rintro (x|⟨i,j⟩)
  · obtain ⟨i,rfl⟩ := h.2 x
    refine ⟨choice s t i true,⟨⟨i,true,rfl⟩,(inc_left ..).mpr rfl⟩,?_⟩
    rintro _ ⟨⟨l,_|_,rfl⟩,u⟩
    · simp [inc_left,choice] at u
    simp [inc_left,choice] at u
    rw [h.1 u]
  refine ⟨choice s t i (decide (t i = j)),⟨⟨i,_,rfl⟩,?_⟩,?_⟩
  · by_cases l : t i = j <;> simp [inc_right,choice,l]
  rintro _ ⟨⟨l,b,rfl⟩,u⟩
  have a : l = i := ((inc_right ..).mp u).1
  subst l
  cases b <;> simp [inc_right,choice] at u <;> simp [u]

theorem inj {s t u v : I → I} (h : picked s t = picked u v) : s = u ∧ t = v := by
  have m (i) : s i = u i ∧ t i = v i := by
    have a : choice s t i true ∈ picked u v := h ▸ (show choice s t i true ∈ picked s t from ⟨i,true,rfl⟩)
    obtain ⟨j,b,e⟩ := a
    cases b <;> simp [choice] at e
    exact ⟨e.2.2.trans (congrArg u e.1.symm),e.2.1.trans (congrArg v e.1.symm)⟩
  exact ⟨funext fun i => (m i).1,funext fun i => (m i).2⟩

theorem c_mem {i j t : I} : inr (j,t) ∈ C i ↔ j = i := by simp [C,eq_comm]

theorem part (i : I) : G.PartAfter U (C i) := by
  refine ⟨range_nonempty _,?_,?_,?_⟩
  · rintro _ ⟨_,rfl⟩
    simp [U]
  · rintro P a _ ⟨j,rfl⟩ _ ⟨t,rfl⟩ b
    by_cases d : j = t
    · exact d ▸ b
    have k : ∃ e, G.ends e = s(inr (i,j),inr (i,t)) := by
      have l : ∀ i j t : I, j ≠ t → ∃ e, G.ends e = s(inr (i,j),inr (i,t)) := by decide +kernel
      exact l i j t d
    exact (a _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ k).mp b
  rintro _ ⟨j,rfl⟩ (u|⟨k,t⟩) n ⟨e,h⟩
  · exact (n ⟨u,rfl⟩).elim
  have a := (inc_right e i j).mp (by simp [Inc,h])
  have b := (inc_right e k t).mp (by simp [Inc,h])
  exact c_mem.mpr (b.1.symm.trans a.1)

theorem order (i) : (C i).ncard = 3 := by
  rw [C,ncard_range_of_injective (by intro a b m;simpa using m),Nat.card_fin]

theorem parts : G.oddParts U = range C := by
  refine Subset.antisymm ?_ (range_subset_iff.mpr fun i => ⟨part i,by rw [order];decide⟩)
  rintro T ⟨p,_⟩
  obtain ⟨x|⟨i,j⟩,m⟩ := p.ne
  · exact (p.outside _ m ⟨x,rfl⟩).elim
  exact ⟨i,(part i).same p (c_mem.mpr rfl) m⟩

theorem connects {M} (m : G.PerfectMatching M) (i : I) :
    ∃ x t : I, (i,t,some x) ∈ M := by
  obtain ⟨e,k,_,⟨t,rfl⟩,y,n,h⟩ := m.crosses_odd (C := C i) (by rw [order];decide)
  rcases e with ⟨j,v,_|x⟩
  · have a := (inc_right _ i t).mp (by rw [Inc,h];simp)
    have d : j = i := a.1
    subst j
    exact (n (show y ∈ C i by
      have q : y ∈ s(inr (i,v+1),inr (i,v+2)) := by
        change y ∈ G.ends (i,v,none)
        rw [h];simp
      rcases Sym2.mem_iff.mp q with rfl|rfl <;> exact c_mem.mpr rfl)).elim
  have d := (inc_right (j,v,some x) i t).mp (by rw [Inc,h];simp)
  exact ⟨x,v,(show j = i from d.1) ▸ k⟩

theorem classify {M} (m : G.PerfectMatching M) :
    ∃ s t : I → I, Function.Bijective s ∧ M = picked s t := by
  choose s t a using connects m
  have j : Function.Injective s := by
    intro i u g
    have b := m.1.free (a i) (a u) (x := inl (s i))
      ((inc_left ..).mpr rfl) ((inc_left ..).mpr (congrArg some g.symm))
    exact congrArg Prod.fst b
  have h := (Finite.injective_iff_bijective).mp j
  have sub : M ⊆ picked s t := by
    rintro ⟨i,v,_|x⟩ w
    · have k : v = t i := by
        by_contra n
        have z := m.1.free w (a i) (x := inr (i,t i))
          ((inc_right ..).mpr ⟨rfl,iff_of_true rfl n⟩)
          ((inc_right ..).mpr ⟨rfl,by simp⟩)
        simp at z
      exact ⟨i,false,by rw [k];rfl⟩
    obtain ⟨u,rfl⟩ := h.2 x
    have r := m.1.free w (a u) (x := inl (s u))
      ((inc_left ..).mpr rfl) ((inc_left ..).mpr rfl)
    exact ⟨u,true,r⟩
  have u := m.count
  have v := (perfect s t h).count
  exact ⟨s,t,h,eq_of_subset_of_ncard_le sub (by omega)⟩

def encode (p : Equiv.Perm I × (I → I)) := picked p.1 p.2

theorem count : {M | G.PerfectMatching M}.ncard = 162 := by
  have h : {M | G.PerfectMatching M} = range encode := by
    refine Subset.antisymm ?_ (range_subset_iff.mpr fun p => perfect _ _ p.1.bijective)
    intro M m
    obtain ⟨s,t,d,rfl⟩ := classify m
    exact ⟨(Equiv.ofBijective s d,t),rfl⟩
  have j : Function.Injective encode :=
    fun p q e => Prod.ext (Equiv.ext fun i => congrFun (inj e).1 i) (inj e).2
  rw [h,ncard_range_of_injective j,Nat.card_prod,Nat.card_fun,
    Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,Nat.card_fin]
  decide

theorem odd_bound (S : Set V) : G.oddCount S ≤ 3 := by
  rw [G.odd_count_eq]
  by_cases a : U ⊆ S
  · have meet (p : G.oddParts S) : ∃ i, ∃ j, inr (i,j) ∈ p.val := by
      obtain ⟨v|⟨i,j⟩,w⟩ := p.property.1.ne
      · exact (p.property.1.outside _ w (a ⟨v,rfl⟩)).elim
      exact ⟨_,_,w⟩
    choose f t h using meet
    have b : Function.Injective f := by
      intro p q e
      have l : ∀ i j t : I, j ≠ t → ∃ e, G.ends e = s(inr (i,j),inr (i,t)) := by decide +kernel
      have m : inr (f q,t p) ∈ p.val := by rw [← e];exact h p
      apply Subtype.ext
      apply p.property.1.same q.property.1 _ (h q)
      by_cases d : t p = t q
      · rwa [← d]
      exact p.property.1.closed _ m _ (q.property.1.outside _ (h q)) (l _ _ _ d)
    simpa [Nat.card_coe_set_eq,I] using Nat.card_le_card_of_injective _ b
  obtain ⟨_,⟨v,rfl⟩,r⟩ := not_subset.mp a
  have meet (p : G.oddParts S) : ∃ i, inl i ∈ p.val := by
    obtain ⟨u|⟨i,j⟩,w⟩ := p.property.1.ne
    · exact ⟨_,w⟩
    exact ⟨v,p.property.1.closed _ w _ r (G.adj_symm ⟨(i,j,some v),rfl⟩)⟩
  choose f t using meet
  have b : Function.Injective f := fun p q e =>
    Subtype.ext (p.property.1.same q.property.1 (t p) (e.symm ▸ t q))
  simpa [Nat.card_coe_set_eq,I] using Nat.card_le_card_of_injective _ b

theorem barrier : G.Barrier U := by
  have e : U.ncard = 3 := by rw [U,ncard_range_of_injective Sum.inl_injective,Nat.card_fin]
  refine ⟨(perfect id id Function.bijective_id).odd_to_set,range_nonempty _,?_,fun W t => ?_⟩
  · have j : Function.Injective C := fun a b h => c_mem.mp
      (show inr (a,0) ∈ C b by rw [← h];exact c_mem.mpr rfl)
    rw [G.odd_count_eq,parts,ncard_range_of_injective j,e,Nat.card_fin]
  rw [← t,e]
  exact odd_bound _

end Xu.Figure54
