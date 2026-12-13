import XuGraph.Chapter06.FlowPair

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}
variable [DecidableEq V] [Fintype V] [Fintype E]
  {P : Finset E} {t : V → ZMod 2} {f : E → ZMod 2} {g : E → ZMod 3}

variable [DecidableEq E]

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem Single.out (s : Single D I S i) : Closed D (I \ {i}) S := by
  intro j m
  by_contra a
  exact (mem_sdiff.mp m).2 (mem_singleton.mpr (s.2.2 _ (mem_sdiff.mp m).1 a))

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem Cross.ne (c : Cross D S i) : D.tail i ≠ D.head i := by
  intro h
  exact c (by rw [h])

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem Single.not_link (s : Single D I S i) : ¬ Link D (I \ {i}) (D.tail i) (D.head i) :=
  fun l => s.2.1 (l.mem s.out)

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem Single.find_terminal (s : Single D I S i) (h : Rooted D I U)
    (w : x = D.tail i ∨ x = D.head i) : ∃ y ∈ U, Link D (I \ {i}) x y := by
  have r : Single D I (comp D (I \ {i}) x) i := by
    refine ⟨s.1,fun t => ?_,fun j m n => ?_⟩
    · rcases w with rfl|rfl
      · exact s.not_link (t.mp mem_comp)
      exact s.not_link (Link.symm (t.mpr mem_comp))
    by_contra a
    exact n (closed_comp _ (mem_sdiff.mpr ⟨m,mt mem_singleton.mp a⟩))
  obtain ⟨y,m,b⟩ := h r
  exact ⟨y,b,m⟩

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem Single.active (s : Single D I S i) (h : Rooted D I U) (w : x ∈ Touched D {i}) :
    ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ Link D I x y ∧ Link D I y z := by
  obtain ⟨y,b,c⟩ := s.find_terminal h (.inl rfl)
  obtain ⟨z,e,f⟩ := s.find_terminal h (.inr rfl)
  have n : y ≠ z := by rintro rfl; exact s.not_link (c.trans f.symm)
  have p : Link D I (D.tail i) y := c.mono sdiff_subset
  have q : Link D I (D.head i) z := f.mono sdiff_subset
  refine ⟨y,b,z,e,n,?_,(p.symm.trans (.ends s.1)).trans q⟩
  obtain ⟨j,m,a⟩ := w
  obtain rfl := mem_singleton.mp m
  rcases a with rfl|rfl
  · exact p
  exact (Link.ends s.1).symm.trans p

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem Single.marked (s : Single D I S i) (h : Rooted D I U)
    (w : x = D.tail i ∨ x = D.head i) (a : x ∉ U) :
    Active D (I \ {i}) (U ∪ Touched D {i}) x := by
  obtain ⟨y,b,c⟩ := s.find_terminal h w
  exact ⟨.inr ⟨i,mem_singleton_self _,w.elim (fun e => .inl e.symm) (fun e => .inr e.symm)⟩,
    y,.inl b,by rintro rfl; contradiction,c⟩

omit [Fintype V] [DecidableEq E] in
theorem bd_rescale (w : V → ZMod 3) (c : ∀ i ∈ I, w (D.tail i) = w (D.head i))
    (p : Live I g) (v : V) :
    bd D (fun i => w (D.tail i) * g i) v = w v * bd D g v := by
  unfold bd
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ I
  · have s := c i m
    unfold pulse
    split_ifs with a b <;> simp_all
  simp [p m,pulse]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem pick_factor (a b : ZMod 3) (n : b ≠ 0) {R : Prop} (h : ¬ R → a ≠ 0) :
    ∃ r : ZMod 3, r ≠ 0 ∧ (r*a + b ≠ 0 ↔ R) := by
  by_cases m : R
  · have e : ∀ a b : ZMod 3, b ≠ 0 → ∃ r : ZMod 3, r ≠ 0 ∧ r*a+b ≠ 0 := by decide
    obtain ⟨r,s,t⟩ := e a b n
    exact ⟨r,s,iff_of_true t m⟩
  have e : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → ∃ r : ZMod 3, r ≠ 0 ∧ r*a+b = 0 := by decide
  obtain ⟨r,s,t⟩ := e a b (h m) n
  exact ⟨r,s,iff_of_false (fun z => z t) m⟩

end DGraph.Six

end
end Xu
