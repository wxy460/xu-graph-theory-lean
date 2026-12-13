import XuGraph.Chapter04.CubeRotationSpace
import XuGraph.Chapter04.CubeDescent

namespace Xu.Dissection.Cube
open Set Tiling
noncomputable section

theorem chart (C : Cube) (h : ∀ k, C.Facing k) :
    ∃ l : Space, (∀ p : Space, p ∈ ClosedRegion C.walls ↔ ∀ k, l k ≤ p k ∧ p k ≤ l k+C.side) ∧
      (∀ p : Space, p ∈ Core C.walls ↔ ∀ k, l k < p k ∧ p k < l k+C.side) := by
  unfold Facing at h
  choose a f using h
  have b (k) : C.dir (a k) k = 1 ∨ C.dir (a k) k = -1 := by
    have m := f k (C.dir (a k))
    rw [axis_dir,if_pos rfl] at m
    exact (mul_eq_zero.mp (show (C.dir (a k) k-1)*(C.dir (a k) k- -1) = 0 by linarith)).imp
      sub_eq_zero.mp sub_eq_zero.mp
  have inj : Function.Injective a := by
    intro k j e
    by_contra u
    have m := f j (basis k)
    rw [← e,axis_basis] at m
    simp [basis,Ne.symm u] at m
    rcases b k with g|g <;> linarith
  have onto := Finite.surjective_of_injective inj
  let l (k) := if C.dir (a k) k = 1 then C.lo (a k) else -(C.lo (a k)+C.side)
  refine ⟨l,fun p => ?_,fun p => ?_⟩
  · rw [closed_iff,onto.forall]
    apply forall_congr'
    intro k
    rw [f]
    rcases b k with g|g <;> norm_num [l,g]
    constructor <;> rintro ⟨u,v⟩ <;> exact ⟨by linarith,by linarith⟩
  rw [core_iff,onto.forall]
  apply forall_congr'
  intro k
  rw [f]
  rcases b k with g|g <;> norm_num [l,g]
  constructor <;> rintro ⟨u,v⟩ <;> exact ⟨by linarith,by linarith⟩

variable {E : Type*} {D : E → Cube} {w : ℝ}

structure Tiled (w : ℝ) (D : E → Cube) : Prop where
  positive : ∀ i, 0 < (D i).side
  fits : ∀ i, ClosedRegion (D i).walls ⊆ ClosedRegion (standard w).walls
  cover : ∀ p ∈ ClosedRegion (standard w).walls, ∃ i, p ∈ ClosedRegion (D i).walls
  disjoint : ∀ i j, ∀ p ∈ Core (D i).walls, p ∈ Core (D j).walls → i = j

theorem Tiled.partition_of (h : Tiled w D) :
    Partition (standard w).walls (fun i => (D i).walls) :=
  partition (fun i => (D i).solid (h.positive i)) h.fits h.cover h.disjoint

theorem Tiled.facing [Finite E] (h : Tiled w D) (i) : ∀ k, (D i).Facing k :=
  fun k => aligned h.partition_of k i

theorem Tiled.bounds (h : Tiled w D) {i} {l : Space}
    (c : ∀ p : Space, p ∈ ClosedRegion (D i).walls ↔ ∀ k, l k ≤ p k ∧ p k ≤ l k+(D i).side)
    (j) : 0 ≤ l j ∧ l j+(D i).side ≤ w := by
  have a := h.positive i
  have m := h.fits i ((c l).mpr fun k => ⟨le_rfl,(lt_add_of_pos_right _ a).le⟩)
  have n := h.fits i ((c (fun k => l k+(D i).side)).mpr fun k =>
    ⟨(lt_add_of_pos_right _ a).le,le_rfl⟩)
  exact ⟨((standard_hit _ _).mp m j).1,((standard_hit _ _).mp n j).2⟩

theorem Tiled.smaller [Nontrivial E] (h : Tiled w D) {i} {l : Space}
    (c : ∀ p : Space, p ∈ ClosedRegion (D i).walls ↔ ∀ k, l k ≤ p k ∧ p k ≤ l k+(D i).side) :
    (D i).side < w := by
  by_contra! g
  obtain ⟨j,n⟩ := exists_ne i
  obtain ⟨p,r⟩ := h.partition_of.solid j
  have s := (standard_hit _ _).mp (h.fits j (core_in r))
  apply n
  symm
  apply h.partition_of.separate i j p _ r
  apply (c p).mpr
  intro k
  obtain ⟨a,b⟩ := h.bounds c k
  obtain ⟨u,v⟩ := s k
  exact ⟨by linarith,by linarith⟩

def base (D : Cube) (l : Space) : Tile := ⟨l 0,l 1,D.side⟩

theorem equal_sides [Finite E] [Nontrivial E] (h : Tiled w D) :
    ∃ i j, i ≠ j ∧ (D i).side = (D j).side := by
  classical
  by_contra! n
  choose l closedC openC using fun i => chart (D i) (h.facing i)
  let i := Classical.arbitrary E
  have p := (h.positive i).trans (h.smaller (closedC i))
  apply Stack.impossible (t := fun i => base (D i) (l i)) (z := fun i => l i 2) (w := w)
  refine ⟨p,?_,fun i => h.smaller (closedC i),fun i j e => of_not_not fun b => n _ _ b e,?_,?_⟩
  · intro i
    have b := h.bounds (closedC i)
    exact ⟨⟨h.positive i,(b 0).1,(b 0).2,b 1⟩,b 2⟩
  · intro x y z x1 x2 y1 y2 z1 z2
    let a : Space := ![x,y,z]
    have c : a ∈ ClosedRegion (standard w).walls := (standard_hit w a).mpr (by
      intro j
      fin_cases j
      · exact ⟨x1,x2⟩
      · exact ⟨y1,y2⟩
      exact ⟨z1,z2⟩)
    obtain ⟨i,b⟩ := h.cover _ c
    have g := (closedC i _).mp b
    exact ⟨i,⟨(g 0).1,(g 0).2,g 1⟩,g 2⟩
  intro i j x y z a x1 x2 b y1 y2
  refine h.partition_of.separate i j ![x,y,z] ((closedC i _).mpr ?_) ((openC j _).mpr ?_)
  · intro r
    fin_cases r
    · exact ⟨a.1,a.2.1⟩
    · exact a.2.2
    exact ⟨x1,x2⟩
  intro r
  fin_cases r
  · exact ⟨b.1,b.2.1⟩
  · exact b.2.2
  exact ⟨y1,y2⟩

def volume (D : Cube) := D.side ^ 3

theorem no_perfect [Finite E] [Nontrivial E] (h : Tiled w D) :
    ∃ i j, i ≠ j ∧ (D i).volume = (D j).volume := by
  obtain ⟨i,j,n,e⟩ := equal_sides h
  exact ⟨i,j,n,by rw [volume,volume,e]⟩

def Perfect (w : ℝ) (D : E → Cube) :=
  Finite E ∧ Nontrivial E ∧ Tiled w D ∧ Function.Injective (fun i => (D i).volume)

theorem impossible (w : ℝ) (D : E → Cube) : ¬Perfect w D := by
  rintro ⟨f,t,h,p⟩
  obtain ⟨i,j,m,r⟩ := no_perfect h
  exact m (p r)

end
end Xu.Dissection.Cube
