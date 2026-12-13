import XuGraph.Chapter04.TriangleRotation
import XuGraph.Chapter04.TriangleDescent
import Mathlib.Data.Real.Sqrt

namespace Xu.Dissection.Equilateral
open Tris Set
noncomputable section

theorem chart (T : Equilateral) (h : T.Parallel) :
    ∃ t : Tri, t.size = T.side ∧
      (∀ p : Plane, p ∈ ClosedRegion T.walls ↔ t.hit p.1 p.2) ∧
      ∀ p : Plane, p ∈ Core T.walls ↔ t.inner p.1 p.2 := by
  have cases : T.a = 0 ∧ (T.b = 1 ∨ T.b = -1) ∨ T.b = 0 ∧ (T.a = 1 ∨ T.a = -1) ∨
      T.a = T.b ∧ (T.b = 1 ∨ T.b = -1) := by
    have n := T.unit
    rcases h with e|e|e
    · rw [e] at n
      exact .inl ⟨e,(mul_eq_zero.mp (show (T.b-1)*(T.b- -1) = 0 by linarith)).imp
        sub_eq_zero.mp sub_eq_zero.mp⟩
    · rw [e] at n
      exact .inr (.inl ⟨e,(mul_eq_zero.mp (show (T.a-1)*(T.a- -1) = 0 by linarith)).imp
        sub_eq_zero.mp sub_eq_zero.mp⟩)
    rw [e] at n
    exact .inr (.inr ⟨e,(mul_eq_zero.mp (show (T.b-1)*(T.b- -1) = 0 by linarith)).imp
      sub_eq_zero.mp sub_eq_zero.mp⟩)
  rcases cases with ⟨e,f|f⟩|⟨e,f|f⟩|⟨e,f|f⟩
  refine ⟨⟨false,T.w,T.u,T.side⟩,rfl,?_⟩
  rotate_left 1
  refine ⟨⟨true,-T.w,-T.u,T.side⟩,rfl,?_⟩
  rotate_left 1
  refine ⟨⟨false,T.u,T.v,T.side⟩,rfl,?_⟩
  rotate_left 1
  refine ⟨⟨true,-T.u,-T.v,T.side⟩,rfl,?_⟩
  rotate_left 1
  refine ⟨⟨true,-T.v,-T.w,T.side⟩,rfl,?_⟩
  rotate_left 1
  refine ⟨⟨false,T.v,T.w,T.side⟩,rfl,?_⟩
  rotate_left 1
  all_goals
    constructor <;> intro p <;>
      simp only [covered,inside,Tri.hit,Tri.inner,Bool.false_eq_true,↓reduceIte,
        X,Y,Z,form_apply,side,e,f] <;>
      constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

variable {E : Type*} [Finite E] {D : E → Equilateral} {l : ℝ}

structure Tiled (l : ℝ) (D : E → Equilateral) : Prop where
  positive : ∀ i, 0 < (D i).side
  fits : ∀ i, ClosedRegion (D i).walls ⊆ ClosedRegion (standard l).walls
  cover : ∀ p ∈ ClosedRegion (standard l).walls, ∃ i, p ∈ ClosedRegion (D i).walls
  disjoint : ∀ i j, ∀ p ∈ Core (D i).walls, p ∈ Core (D j).walls → i = j

omit [Finite E] in
theorem Tiled.partition_of (h : Tiled l D) :
    Partition (standard l).walls (fun i => (D i).walls) :=
  partition (fun i => (D i).solid (h.positive i)) h.fits h.cover h.disjoint

theorem Tiled.aligned (h : Tiled l D) : ∀ i, (D i).Parallel :=
  parallel h.partition_of

variable [Nontrivial E]

omit [Finite E] in
theorem Tiled.smaller (h : Tiled l D) {i} {t : Tri}
    (s : t.size = (D i).side) (c : ∀ p : Plane, p ∈ ClosedRegion (D i).walls ↔ t.hit p.1 p.2) :
    t.size < l := by
  have k (x y) (m : t.hit x y) : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ l :=
    (standard_hit l (x,y)).mp (h.fits i ((c (x,y)).mpr m))
  have p : 0 < t.size := s.symm ▸ h.positive i
  unfold Tri.hit at k c
  cases e : t.up
  · simp only [e,Bool.false_eq_true,↓reduceIte] at k
    have f := (k (t.a-t.size) t.b ⟨by linarith,le_rfl,by linarith⟩).1
    have g := (k t.a (t.b-t.size) ⟨le_rfl,by linarith,by linarith⟩).2.1
    have z := (k t.a t.b ⟨le_rfl,le_rfl,by linarith⟩).2.2
    linarith
  simp only [e,↓reduceIte] at k c
  obtain ⟨a,b,_⟩ := k t.a t.b ⟨le_rfl,le_rfl,by linarith⟩
  have z := (k (t.a+t.size) t.b ⟨by linarith,le_rfl,by linarith⟩).2.2
  by_contra! q
  obtain ⟨j,n⟩ := exists_ne i
  obtain ⟨w,r⟩ := h.partition_of.solid j
  obtain ⟨x,y,m⟩ := (standard_hit l w).mp (h.fits j (core_in r))
  exact n (h.partition_of.separate i j w ((c w).mpr ⟨by linarith,by linarith,by linarith⟩) r).symm

theorem equal_sides (h : Tiled l D) : ∃ i j, i ≠ j ∧ (D i).side = (D j).side := by
  classical
  by_contra! n
  choose t size inC inO using fun i => chart (D i) (h.aligned i)
  have m (x y) : present t x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ l := by
    rw [← show (x,y) ∈ ClosedRegion (standard l).walls ↔ 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ l from
      standard_hit l (x,y)]
    refine ⟨?_,fun u => ?_⟩
    · rintro ⟨i,k⟩
      exact h.fits i ((inC i (x,y)).mpr k)
    obtain ⟨i,b⟩ := h.cover _ u
    exact ⟨i,(inC i (x,y)).mp b⟩
  have p (i) : 0 < (t i).size := by rw [size]; exact h.positive i
  have w (i) : (t i).size < l := h.smaller (size i) (inC i)
  let i := Classical.arbitrary E
  refine no_grid ⟨p,?_,?_,?_⟩ m w ((p i).trans (w i))
  · intro i j e
    exact of_not_not fun d => n i j d ((size i).symm.trans (e.trans (size j)))
  · intro i j x y a b
    exact h.partition_of.separate i j (x,y) ((inC i (x,y)).mpr a) ((inO j (x,y)).mpr b)
  intro x y z w a b
  obtain ⟨e,f,g⟩ := (m x y).mp a
  obtain ⟨r,s,k⟩ := (m z w).mp b
  exact (m _ _).mpr ⟨by linarith,by linarith,by linarith⟩

def area (T : Equilateral) := Real.sqrt 3 / 4 * T.side ^ 2

theorem no_perfect (h : Tiled l D) : ∃ i j, i ≠ j ∧ (D i).area = (D j).area := by
  obtain ⟨i,j,n,e⟩ := equal_sides h
  exact ⟨i,j,n,by rw [area,area,e]⟩

def Perfect (l : ℝ) (D : E → Equilateral) :=
  Finite E ∧ Nontrivial E ∧ Tiled l D ∧ Function.Injective (fun i => (D i).area)

omit [Finite E] [Nontrivial E] in
theorem impossible (l : ℝ) (D : E → Equilateral) : ¬Perfect l D := by
  rintro ⟨f,t,h,p⟩
  obtain ⟨i,j,m,r⟩ := no_perfect h
  exact m (p r)

end
end Xu.Dissection.Equilateral
