import XuGraph.Chapter04.FanLemma

namespace Xu.BetweenTips
open Finset
open scoped Classical
variable {V : Type*} {T M : Finset V} {l : List V}

def Clear (T M : Finset V) (l : List V) := ∀ v ∈ l, v ∉ T ∧ v ∉ M

def Segment (T M : Finset V) (l : List V) :=
  ∃ u a h b t, l = u ++ a :: (h ++ b :: t) ∧ a ∈ T ∧ b ∈ T ∧ Clear T M h

noncomputable def hits (T : Finset V) (l : List V) := (l.filter (· ∈ T)).length

theorem next (no : ¬Segment T M l) (lt : hits M l < hits T l) :
    hits T l = hits M l + 1 ∧
    ∃ h b t, l = h ++ b :: t ∧ b ∈ T ∧ Clear T M h := by
  induction l with
  | nil => simp [hits] at lt
  | cons x l ih =>
    have r : ¬ Segment T M l := by
      rintro ⟨u,a,h,b,t,rfl,i,j,z⟩
      exact no ⟨x :: u,a,h,b,t,rfl,i,j,z⟩
    by_cases a : x ∈ T
    · have b : hits T l ≤ hits M l := by
        by_contra! d
        obtain ⟨_,h,y,t,rfl,j,z⟩ := ih r d
        exact no ⟨[],x,h,y,t,rfl,a,j,z⟩
      refine ⟨?_,[],x,l,rfl,a,by simp [Clear]⟩
      by_cases w : x ∈ M <;> simp [hits,a,w] at lt ⊢ <;> unfold hits at b <;> omega
    have t : hits M l < hits T l := by
      by_cases w : x ∈ M <;> simp [hits,a,w] at lt ⊢ <;> omega
    obtain ⟨eq,h,b,u,m,j,z⟩ := ih r t
    have g : x ∉ M := by
      intro v
      simp [hits,a,v] at lt eq
      omega
    refine ⟨by simpa [hits,a,g] using eq,x :: h,b,u,by rw [m];rfl,j,?_⟩
    intro v i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨a,g⟩
    exact z _ i

theorem linear (t : hits M l + 1 < hits T l) : Segment T M l := by
  by_contra a
  have := (next a (by omega)).1
  omega

theorem total (nd : l.Nodup) (s : T ⊆ l.toFinset) : hits T l = T.card := by
  unfold hits
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  apply congrArg card
  ext v
  simp only [mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun i => ⟨s i,i⟩⟩

theorem linear_or_turn (nd : l.Nodup) (a : T ⊆ l.toFinset) (b : M ⊆ l.toFinset)
    (dis : Disjoint T M) (t : 2 ≤ T.card) (h : M.card < T.card) :
    ∃ p q, l = p ++ q ∧ Segment T M (q ++ p) := by
  rcases M.eq_empty_or_nonempty with z|⟨m,i⟩
  · refine ⟨[],l,rfl,?_⟩
    rw [List.append_nil]
    apply linear
    rw [total nd a,z]
    simpa [hits] using t
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp (b i))
  have j := disjoint_left.mp dis.symm i
  have c := total nd a
  have e := total nd b
  have f : hits M (v ++ u) + 1 < hits T (v ++ u) := by
    simp [hits,List.filter_append,j,i] at c e ⊢
    omega
  obtain ⟨s,x,w,y,t,mv,jx,jy,k⟩ := linear f
  refine ⟨u ++ [m],v,by simp,s,x,w,y,t ++ [m],?_,jx,jy,k⟩
  rw [← List.append_assoc,mv]
  simp

end Xu.BetweenTips
