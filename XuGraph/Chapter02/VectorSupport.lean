import XuGraph.Chapter02.SignedEdges

namespace Xu
open Finset Matrix
variable {V E : Type*} {R : Finset E} {f : E → ℝ}

def SupportedIn (R : Finset E) (f : E → ℝ) := ∀ e ∉ R, f e = 0

theorem Chain.CycleEdges.nonempty {T : E → V → V → Prop} (c : Chain.CycleEdges T R) :
    R.Nonempty := by
  obtain ⟨x,p,h,m⟩ := c
  obtain ⟨e,a⟩ := List.exists_mem_of_length_pos h.1
  exact ⟨e,(m _).mpr a⟩

theorem SignedSupport.ne_zero (h : SignedSupport R f) (ne : R.Nonempty) : f ≠ 0 := by
  obtain ⟨e,m⟩ := ne
  exact fun a => (h.nonzero.mpr m) (congrFun a e)

namespace DGraph
variable (D : DGraph V E) [DecidableEq V] [Fintype V] [Fintype E]

theorem forest_support (h : (D.underlying.onEdges R).Forest)
    (v : f ∈ D.cycleSpace) (s : SupportedIn R f) : f = 0 := by
  classical
  funext e
  by_cases m : e ∈ R
  swap
  · exact s e m
  obtain ⟨S,k⟩ := D.underlying.forest_on_iff.mp h e m
  have z := D.orthogonal (D.mem_cutSpace.mpr (D.cutSign_vector S)) v
  rw [dotProduct,sum_eq_single e] at z
  · have ne : D.cutSign S e ≠ 0 := by
      rcases (D.cut_sign_cases S).1 ((k _ m).mpr rfl) with a|a <;> simp [a]
    exact (mul_eq_zero.mp z).resolve_left ne
  · intro a _ ne
    by_cases u : a ∈ R
    · rw [(D.cut_sign_cases S (e := a)).2 (mt (k a u).mp ne),zero_mul]
    rw [s a u,mul_zero]
  exact fun a => (a (mem_univ _)).elim

theorem cycle_support_iff (R : Finset E) :
    (∃ f ∈ D.cycleSpace, f ≠ 0 ∧ SupportedIn R f) ↔
      ∃ C ⊆ R, Chain.CycleEdges D.underlying.step C := by
  classical
  constructor
  · rintro ⟨f,b,n,s⟩
    by_contra! no
    exact n (D.forest_support (D.underlying.forest_no_cycle.mpr no) b s)
  rintro ⟨C,sub,c⟩
  obtain ⟨f,h,a⟩ := D.signed_cycle c
  exact ⟨f,h,a.ne_zero c.nonempty,fun e n => a.2 e (mt (@sub e) n)⟩

theorem cycle_vector_iff :
    (∃ f, D.CycleVector f ∧ f ≠ 0) ↔ ∃ C, Chain.CycleEdges D.underlying.step C := by
  simpa only [D.mem_cycleSpace,SupportedIn,mem_univ,not_true_eq_false,IsEmpty.forall_iff,
    implies_true,and_true,subset_univ,true_and] using D.cycle_support_iff univ

theorem cut_support_iff (R : Finset E) :
    (∃ g ∈ D.cutSpace, g ≠ 0 ∧ SupportedIn R g) ↔
      ∃ B ⊆ R, D.underlying.Bond B := by
  classical
  constructor
  · rintro ⟨g,b,n,s⟩
    obtain ⟨p,rfl⟩ := D.mem_cutSpace.mp b
    obtain ⟨e,ne⟩ := Function.ne_iff.mp n
    have diff : p (D.tail e) ≠ p (D.head e) := sub_ne_zero.mp ne
    let S := {v | p v = p (D.tail e)}
    have cross (i) : i ∈ D.underlying.cutFin S ↔ ¬ (D.tail i ∈ S ↔ D.head i ∈ S) :=
      D.underlying.mem_cutFin.trans (D.underlying.sides rfl)
    have m : e ∈ D.underlying.cutFin S := (cross e).mpr (fun h => diff (h.mp rfl).symm)
    have incl : D.underlying.cutFin S ⊆ R := by
      intro i a
      by_contra u
      have eq : p (D.tail i) = p (D.head i) := sub_eq_zero.mp (s i u)
      exact (cross i).mp a (by simp [S,eq])
    obtain ⟨B,r,t⟩ := D.underlying.cut_has_bond (B := D.underlying.cutFin S)
      ⟨⟨S,fun _ => D.underlying.mem_cutFin⟩,e,m⟩
    exact ⟨B,r.trans incl,t⟩
  rintro ⟨B,sub,b⟩
  obtain ⟨g,h,t⟩ := D.signed_cut b.1.1
  exact ⟨g,D.mem_cutSpace.mpr h,t.ne_zero b.1.2,fun e n => t.2 e (mt (@sub e) n)⟩

theorem cut_vector_iff :
    (∃ g, D.CutVector g ∧ g ≠ 0) ↔ ∃ B, D.underlying.Bond B := by
  simpa only [D.mem_cutSpace,SupportedIn,mem_univ,not_true_eq_false,IsEmpty.forall_iff,
    implies_true,and_true,subset_univ,true_and] using D.cut_support_iff univ

end DGraph
end Xu
