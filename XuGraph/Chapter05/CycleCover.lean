import XuGraph.Chapter05.MatchingDegree
import XuGraph.Chapter01.MooreExamples

namespace Xu.UGraph
open Set
variable {n : ℕ}

def everyOther (n m : ℕ) (h : 2*m ≤ n+2) : Fin m → Fin (n+1) :=
  fun i => ⟨2*i.val,by omega⟩

theorem alternate_size (n m : ℕ) (h : 2*m ≤ n+2) : (range (everyOther n m h)).ncard = m := by
  have i : Function.Injective (everyOther n m h) := by
    intro x y e
    have eq : 2*x.val = 2*y.val := congrArg Fin.val e
    omega
  rw [ncard_range_of_injective i,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem rim_loopless (p : 0 < n) : (cycleGraph n).Loopless := by
  intro e
  rw [Loop,cycleGraph,Sym2.mk_isDiag_iff]
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split at this <;> simp_all

theorem alternating_matching (p : 0 < n) :
    (cycleGraph n).Matching (range (everyOther n ((n+1)/2) (by omega))) := by
  haveI : NeZero ((n+1)/2) := ⟨by omega⟩
  refine FreeEdges.matching ?_ (rim_loopless p) (range_nonempty _)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ v a b
  have h (l : Fin ((n+1)/2)) (w : (cycleGraph n).Inc (everyOther n _ (by omega) l) v) :
      v.val = 2*l.val ∨ v.val = 2*l.val+1 := by
    rcases Sym2.mem_iff.mp w with rfl|rfl
    · exact .inl rfl
    exact .inr (Fin.val_add_one_of_lt (by change 2*l.val < n; omega))
  have := h i a
  have := h j b
  rw [show i = j by omega]

theorem alternating_cover (p : 0 < n) :
    (cycleGraph n).VertexCover (range (everyOther n ((n+2)/2) (by omega))) := by
  haveI : NeZero ((n+2)/2) := ⟨by omega⟩
  refine ⟨rim_loopless p,inferInstance,range_nonempty _,fun e => ?_⟩
  have t (v : Fin (n+1)) (h : v.val%2 = 0) : v ∈ range (everyOther n ((n+2)/2) (by omega)) :=
    ⟨⟨v.val/2,by omega⟩,Fin.ext (by simp [everyOther];omega)⟩
  by_cases a : e.val % 2 = 0
  · exact ⟨e,t e a,by simp [Inc,cycleGraph]⟩
  exact ⟨e+1,t _ (by rw [Fin.val_add_one];split <;> omega),by simp [Inc,cycleGraph]⟩

theorem cycle_values (p : 0 < n) :
    (cycleGraph n).matchNumber = (n+1)/2 ∧ (cycleGraph n).coverNumber = (n+2)/2 := by
  obtain ⟨M,m⟩ := maximum_exists (rim_loopless p)
  obtain ⟨S,s⟩ := minimum_cover_exists (rim_loopless p)
  have a := m.1.bound
  have b := m.2 _ (alternating_matching p)
  have c := s.2 _ (alternating_cover p)
  have d := Hits.estimate (G := cycleGraph n) (T := S) s.1.2.2.2
    (fun x _ => (cycle_regular n x).le)
  rw [m.number,s.number]
  rw [alternate_size] at b c
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at a
  rw [(counts n).2.2.2] at d
  omega

end Xu.UGraph
