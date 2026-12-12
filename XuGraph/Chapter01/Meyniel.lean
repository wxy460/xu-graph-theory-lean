import XuGraph.Chapter01.BondyThomassen
import XuGraph.Chapter01.StrongBounds

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

def MeynielCondition := ∀ x y, x ≠ y → ¬D.Adj x y → 2*D.order-1 ≤ D.degree x + D.degree y
def GhouilaHouriCondition := ∀ x, D.order ≤ D.degree x
def NashWilliamsCondition := D.order ≤ 2*D.minDegree
def WoodallCondition := ∀ x y, x ≠ y → ¬D.Arc x y → D.order ≤ D.outDegree x + D.inDegree y

theorem strong_positive (s : D.Simple) (strong : D.Strong) (n : 2 ≤ D.order) :
    0 < D.minIn := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
  change 1 ≤ D.minIn
  unfold minIn minValue
  rw [le_inf'_iff]
  intro v _
  obtain ⟨u,ne⟩ := exists_ne v
  obtain ⟨a,_,b,hb,arc⟩ := D.exit_arc strong {v}ᶜ ⟨u,ne⟩ ⟨v,fun h => h rfl⟩
  have eq : b = v := not_not.mp hb
  rw [in_card s]
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,eq ▸ arc⟩⟩

theorem meyniel (s : D.Simple) (strong : D.Strong) (n : 2 ≤ D.order)
    (bound : D.MeynielCondition) : D.Hamiltonian := by
  obtain ⟨k,hk,_⟩ := D.cycle_of_minIn s (D.strong_positive s strong n)
  obtain ⟨a,C,h⟩ := (Chain.extrema (R := D.step) (not_not.mpr ⟨k,hk⟩)).2
  have le : C.length ≤ D.order := (Chain.CycleLength.bound
    (show Chain.CycleLength D.step C.length from ⟨a,C,h.1,rfl⟩)).2
  rcases le.eq_or_lt with eq|short
  · exact ⟨a,C,Chain.HamiltonCycle.of_length h.1 eq⟩
  obtain ⟨b,u,x,A,B,same,pos,_,out,_,miss,small⟩ := bondy_thomassen s strong h short
  have last : u ∈ A.vertices.tail := by
    rw [A.last_of_tail pos]
    exact List.mem_append_right _ List.mem_cons_self
  have m := (same.2.2 u).mp ((A.mem_append B u).mpr (.inl A.end_mem))
  have high := bound x u (fun e => out (e.symm ▸ m)) (miss u last)
  omega

theorem ghouila_houri (s : D.Simple) (strong : D.Strong) (bound : D.GhouilaHouriCondition) :
    D.Hamiltonian := by
  have n : 2 ≤ D.order := by
    haveI := D.vertices
    by_contra low
    haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by unfold order at low;omega)
    obtain ⟨x⟩ := D.vertices
    have h := bound x
    rw [← linkSum_degree s,linkSum,sum_eq_zero] at h
    · exact Fintype.card_pos.not_ge h
    intro y _
    rw [Subsingleton.elim y x]
    exact links_none (not_or.mpr ⟨no_self s x,no_self s x⟩)
  apply D.meyniel s strong n
  intro x y _ _
  exact (Nat.sub_le _ _).trans (by rw [two_mul];exact Nat.add_le_add (bound x) (bound y))

theorem woodall_strong (s : D.Simple) (bound : D.WoodallCondition) : D.Strong := by
  by_contra bad
  obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,empty⟩ := D.no_out bad
  have a := D.no_out_bound s empty hx
  have b := D.no_in_bound s empty hy
  have high := bound x y (fun e => hy (e ▸ hx)) (D.no_out_arc empty hx hy)
  have eq : S.ncard + Sᶜ.ncard = D.order := by
    rw [Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card];rfl
  omega

theorem woodall (s : D.Simple) (n : 2 ≤ D.order) (bound : D.WoodallCondition) :
    D.Hamiltonian := by
  apply D.meyniel s (D.woodall_strong s bound) n
  intro x y ne missing
  have a := bound x y ne (fun h => missing (.inl h))
  have b := bound y x ne.symm (fun h => missing (.inr h))
  unfold degree
  omega

theorem nash_williams (s : D.Simple) (n : 2 ≤ D.order) (bound : D.NashWilliamsCondition) :
    D.Hamiltonian := by
  apply D.woodall s n
  intro x y _ _
  rw [NashWilliamsCondition,two_mul] at bound
  exact bound.trans (add_le_add
    ((min_le_left _ _).trans (show D.minOut ≤ D.outDegree x from inf'_le _ (mem_univ _)))
    ((min_le_right _ _).trans (show D.minIn ≤ D.inDegree y from inf'_le _ (mem_univ _))))

theorem singleton_meyniel :
    singletonTournament.Simple ∧ singletonTournament.Strong ∧ singletonTournament.MeynielCondition ∧
      singletonTournament.WoodallCondition ∧ singletonTournament.NonHamiltonian :=
  ⟨singletonTournament.tournament_simple singleton_exception.1,singleton_exception.2.1,
    fun x y ne => (ne (Subsingleton.elim x y)).elim,
    fun x y ne => (ne (Subsingleton.elim x y)).elim,singleton_exception.2.2⟩

end Xu.DGraph
