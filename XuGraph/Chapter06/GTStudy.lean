import XuGraph.Chapter06.GTStar

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {a b c d x y u v : V}

theorem NoTriangle.three_iff (t : G.NoTriangle) (n : a ≠ b) (h : ¬ G.Adj a b) :
    G.threeSteps a b ↔ ∃ x y, [a,x,y,b].Nodup ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y b := by
  refine ⟨?_,fun ⟨x,y,_,p,q,r⟩ => ⟨x,y,p,q,r⟩⟩
  rintro ⟨x,y,p,q,r⟩
  refine ⟨x,y,?_,p,q,r⟩
  have i : a ≠ y := by rintro rfl; exact h r
  have j : x ≠ b := by rintro rfl; exact h p
  simp [t.loopless.ne p,t.loopless.ne q,t.loopless.ne r,i,j,n]

theorem NoTriangle.diagonal_iff (t : G.NoTriangle) (n : a ≠ b) (h : ¬ G.Adj a b) :
    (G.diagonal n).NoTriangle ↔ ¬ G.threeSteps a b := by
  refine ⟨?_,t.diagonal n h⟩
  rintro f ⟨x,y,p,q,r⟩
  have e : identifyEnds n b = identifyEnds n a := by rw [identify_self,identify_other n n]
  exact f (identifyEnds n a) (identifyEnds n x) (identifyEnds n y)
    ((diagonal_adj n _ _).mpr ⟨a,x,p,rfl,rfl⟩)
    ((diagonal_adj n _ _).mpr ⟨b,y,G.adj_symm r,e,rfl⟩)
    ((diagonal_adj n _ _).mpr ⟨x,y,q,rfl,rfl⟩)

theorem NoTriangle.length_four (t : G.NoTriangle) (s : G.Simple)
    (p : G.Walk a a) (c : p.IsCycle) : 4 ≤ p.length := by
  have i := G.simple_cycle_lower s p c
  by_contra! k
  have l : p.length = 3 := by omega
  cases p with
  | nil => contradiction
  | @cons _ b _ e ab p =>
    cases p with
    | nil => contradiction
    | @cons _ v _ f bv p =>
      cases p with
      | nil => contradiction
      | @cons _ w _ g vw p =>
        have h : w = a := p.zero_endpoints (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj l)))
        subst w
        exact t a b v ⟨e,ab⟩ (G.adj_symm ⟨g,vw⟩) ⟨f,bv⟩

theorem Representation.four_boundary [Fintype V] [Fintype E] (R : G.PlaneGraph)
    (s : G.Simple) (t : G.NoTriangle) (h : 5 * G.order ≤ 3 * G.size + 2) :
    ∃ U a, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 4 ∧ R.faceDegree U = 4 ∧
      ∀ e, e ∈ R.boundary U ↔ e ∈ p.edges := by
  obtain ⟨n,U,k⟩ := R.short_face h
  obtain ⟨a,p,hp,l,w⟩ := R.boundary_length n U
  have z := t.length_four s p hp
  refine ⟨U,a,p,hp,by omega,by omega,?_⟩
  have m : p.edges.toFinset ⊆ (R.boundary U).toFinset :=
    fun e i => Set.mem_toFinset.mpr (w _ (List.mem_toFinset.mp i))
  have q := Finset.eq_of_subset_of_card_le m (by
    rw [List.toFinset_card_of_nodup hp.2.2,← Set.ncard_eq_toFinset_card']
    exact (R.boundary_le U).trans (k.trans z))
  intro e
  rw [← Set.mem_toFinset,← q,List.mem_toFinset]

end Xu.UGraph
