import XuGraph.Chapter06.EdgeIndex

namespace Xu.Timetable
open UGraph Finset
variable {X Y : Type*} (p : X → Y → ℕ) {k : ℕ}

abbrev Lesson := Σ x, Σ y, Fin (p x y)
def Feasible (c : Lesson p → Fin k) :=
  ∀ e f, c e = c f → e.1 = f.1 ∨ e.2.1 = f.2.1 → e = f

variable [Nonempty X] [Nonempty Y]

def graph : UGraph (X ⊕ Y) (Lesson p) :=
  ⟨inferInstance,fun e => s(.inl e.1,.inr e.2.1)⟩

def sides : (graph p).Sides where
  X := Set.range Sum.inl
  Y := Set.range Sum.inr
  xne := Set.range_nonempty _
  yne := Set.range_nonempty _
  apart := Set.disjoint_left.mpr (by rintro _ ⟨x,rfl⟩ ⟨y,t⟩; contradiction)
  total := by rintro (x|y); exact .inl ⟨x,rfl⟩; exact .inr ⟨y,rfl⟩
  cross e := ⟨_,⟨e.1,rfl⟩,_,⟨e.2.1,rfl⟩,rfl⟩

omit [Nonempty X] in
theorem feasible_iff (c : Lesson p → Fin k) :
    Feasible p c ↔ (graph p).EdgeColoring k c := by
  constructor
  · rintro h e f ⟨n,z,i,j⟩ q
    apply n
    apply h e f q
    cases z with
    | inl x =>
      simp [graph,Inc] at i j
      exact .inl (i.symm.trans j)
    | inr y =>
      simp [graph,Inc] at i j
      exact .inr (i.symm.trans j)
  intro h e f q a
  by_contra n
  apply h e f _ q
  rcases a with g|g
  · exact ⟨n,.inl e.1,by simp [Inc,graph],by simp [Inc,graph,g]⟩
  exact ⟨n,.inr e.2.1,by simp [Inc,graph],by simp [Inc,graph,g]⟩

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Nonempty X] in
theorem load_teacher (x : X) : (graph p).degree (.inl x) = ∑ y, p x y := by
  unfold degree
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  simp [graph,UGraph.multiplicity]

omit [Nonempty X] in
theorem load_course (y : Y) : (graph p).degree (.inr y) = ∑ x, p x y := by
  unfold degree
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  simp [graph,UGraph.multiplicity]

theorem possible : (∃ c : Lesson p → Fin k, Feasible p c) ↔
    (∀ x, ∑ y, p x y ≤ k) ∧ ∀ y, ∑ x, p x y ≤ k := by
  simp only [feasible_iff]
  change (graph p).EdgeColorable k ↔ _
  rw [← chiEdge_le,(sides p).edge_koenig]
  constructor
  · exact fun a => ⟨fun x => (load_teacher p x).symm.trans_le (((graph p).degree_top _).trans a),
      fun y => (load_course p y).symm.trans_le (((graph p).degree_top _).trans a)⟩
  rintro ⟨i,j⟩
  refine sup'_le (univ_nonempty_iff.mpr (graph p).vertices) _ ?_
  rintro (x|y) _
  · exact (load_teacher p x).trans_le (i x)
  exact (load_course p y).trans_le (j y)

omit [Nonempty X] [DecidableEq X] [DecidableEq Y] in
theorem optimal : IsLeast {k | ∃ c : Lesson p → Fin k, Feasible p c} (graph p).chiEdge := by
  simp only [feasible_iff]
  exact (graph p).chiEdge_spec

def exampleP : Fin 3 → Fin 4 → ℕ :=
  ![![2,1,0,1],![1,0,2,0],![0,1,1,2]]

def slot (e : Lesson exampleP) : Fin 4 :=
  if e.2.2.val = 1 then 1 else
    ![![0,2,0,3],![2,0,0,0],![0,3,2,0]] e.1 e.2.1

set_option synthInstance.maxSize 5000 in
theorem scheduled : Feasible exampleP slot := by
  unfold Feasible
  decide +kernel

theorem minimum : (graph exampleP).chiEdge = 4 := by
  have h := ((graph exampleP).degree_top (.inl 0)).trans
    (sides exampleP).edge_koenig.symm.le
  rw [load_teacher] at h
  have s : ∑ y, exampleP 0 y = 4 := by decide +kernel
  exact le_antisymm (chiEdge_le.mpr ⟨slot,(feasible_iff _ _).mp scheduled⟩) (s.symm.trans_le h)

end Xu.Timetable
