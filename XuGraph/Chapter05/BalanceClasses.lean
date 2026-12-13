import XuGraph.Chapter05.MatchingPartition

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {F : Fin k → Set E}
  {i j : Fin k} {A B : Set E}

namespace MatchingPartition

def change (F : Fin k → Set E) (i j : Fin k) (A B : Set E) (v : Fin k) :=
  if v = i then A else if v = j then B else F v

theorem changed_sum (d : i ≠ j) (w : Set E → ℕ) :
    (∑ v, w (change F i j A B v)) + (w (F i) + w (F j)) =
      (∑ v, w (F v)) + (w A + w B) := by
  let S : Finset (Fin k) := {i,j}
  have a : ∑ v ∈ Sᶜ, w (change F i j A B v) = ∑ v ∈ Sᶜ, w (F v) := by
    refine Finset.sum_congr rfl ?_
    intro v h
    simp [S] at h
    simp [change,h]
  rw [← Finset.sum_add_sum_compl S (fun v => w (change F i j A B v)),
    ← Finset.sum_add_sum_compl S (fun v => w (F v)),a]
  simp [S,d,d.symm,change,add_assoc,add_comm,add_left_comm]

def indicator (e : E) (T : Set E) : ℕ := if e ∈ T then 1 else 0

theorem single (F : Fin k → Set E) (e : E) :
    (∃! i, e ∈ F i) ↔ ∑ i, indicator e (F i) = 1 := by
  simp only [indicator,← Finset.card_filter,Finset.card_eq_one]
  constructor
  · rintro ⟨v,t,h⟩
    exact ⟨v,by ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
                exact ⟨h i,by rintro rfl;exact t⟩⟩
  rintro ⟨v,t⟩
  have eq (i : Fin k) : e ∈ F i ↔ i = v := by
    simpa only [Finset.mem_filter,Finset.mem_singleton,Finset.mem_univ,true_and] using
      (show i ∈ Finset.univ.filter (fun v => e ∈ F v) ↔ i ∈ ({v} : Finset (Fin k)) by rw [t])
  exact ⟨v,(eq _).mpr rfl,fun i => (eq i).mp⟩

theorem indicator_pair (d : Disjoint A B) (e : E) :
    indicator e (A ∪ B) = indicator e A + indicator e B := by
  by_cases a : e ∈ A
  · simp [indicator,a,disjoint_left.mp d a]
  simp [indicator,a]

theorem change_valid (h : G.MatchingPartition F) (d : i ≠ j)
    (m : G.FreeEdges A) (n : G.FreeEdges B) (q : Disjoint A B)
    (t : A ∪ B = F i ∪ F j) : G.MatchingPartition (change F i j A B) := by
  constructor
  · intro v
    unfold change
    split_ifs
    · exact m
    · exact n
    exact h.1 v
  intro e
  rw [single]
  have k := changed_sum (F := F) (A := A) (B := B) d (indicator e)
  rw [← indicator_pair q,t,indicator_pair (h.disjoint d), (single F e).mp (h.2 e)] at k
  omega

theorem total [Fintype E] (h : G.MatchingPartition F) : ∑ i, (F i).ncard = G.size := by
  have q (i : Fin k) : (F i).ncard = ∑ e, indicator e (F i) := by
    simp only [indicator,← Finset.card_filter]
    rw [ncard_eq_toFinset_card']
    congr 1
    ext;simp
  simp_rw [q]
  rw [Finset.sum_comm]
  simp [fun e => (single F e).mp (h.2 e),size]

def squares (F : Fin k → Set E) : ℕ := ∑ i, (F i).ncard^2

theorem minimize [Finite E] (l : G.Loopless) (h : G.MatchingPartition F) :
    ∃ H : Fin k → Set E, G.MatchingPartition H ∧ ∀ i j, (H j).ncard ≤ (H i).ncard + 1 := by
  obtain ⟨H,w,z⟩ := (Set.toFinite {H : Fin k → Set E | G.MatchingPartition H}).exists_minimalFor
    squares _ ⟨F,h⟩
  change G.MatchingPartition H at w
  refine ⟨_,w,fun i j => ?_⟩
  by_contra! q
  have t : i ≠ j := by rintro rfl;omega
  obtain ⟨A,B,m,n,d,g,a,b⟩ := exchange_free l (w.1 i) (w.1 j) (w.disjoint t) (by omega)
  have diff := changed_sum (F := H) (A := A) (B := B) t (fun S => S.ncard^2)
  change squares _ + _ = squares _ + _ at diff
  have gap : A.ncard^2 + B.ncard^2 < (H i).ncard^2 + (H j).ncard^2 := by
    rw [a,← b]
    nlinarith
  have r : squares (change H i j A B) < squares H := by omega
  exact r.not_ge (z (w.change_valid t m n d g) r.le)

end MatchingPartition
end
end Xu.UGraph
