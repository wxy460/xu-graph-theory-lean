import XuGraph.Chapter07.CayleyMinimum

namespace Xu
open Subgroup MulAction
section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

namespace Six

def bits (t : Rows) := [t.1.1,t.1.2,t.2.2.1.1,t.2.2.1.2.1,t.2.2.1.2.2,
  t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2,t.2.1.1,t.2.1.2]

def mask (t : Rows) := (bits t).foldr (fun b x => b.toNat + 2*x) 0

def read (n : ℕ) : Rows :=
  ((n.testBit 0,n.testBit 1),(n.testBit 8,n.testBit 9),
   (n.testBit 2,n.testBit 3,n.testBit 4),(n.testBit 5,n.testBit 6,n.testBit 7))

set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 6000 in
theorem all_patterns : ∀ t, mask t < 1024 ∧ read (mask t) = t := by decide +kernel

set_option maxRecDepth 6000 in
theorem different_patterns : ∀ n : Fin 1024, mask (read n) = n.val := by decide +kernel

def degrees (t : Rows) : Bool := out t false == out t true && into t false == into t true

def balanced (t : Rows) : Bool := degrees t && closed t false == closed t true

def fits (t : Rows) (s : Bool) (k : Fin 3) : Bool :=
  decide (∀ x y : Board, table t (skew k x) (skew k y) =
    table t (skew k unit) (skew k (product s (inverse s x) y)))

def choices (t : Rows) (s : Bool) := (List.finRange 3).filter (fits t s)

def casesOf (f : Rows → Bool) : List ℕ := (List.range 1024).filter (fun i => f (read i))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem count_patterns : (casesOf degrees).length = 120 ∧ (casesOf balanced).length = 96 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem count_laws :
    ((casesOf balanced).filter fun i => !(choices (read i) false).isEmpty).length = 80 ∧
    ((casesOf balanced).filter fun i => !(choices (read i) true).isEmpty).length = 32 ∧
    ((casesOf balanced).filter fun i =>
      !(choices (read i) false).isEmpty && !(choices (read i) true).isEmpty).length = 16 := by
  decide +kernel

theorem test_iff (t : Rows) :
    PointTransitive (fun x y => table t x y = true) ↔ balanced t = true := by
  constructor
  · intro a
    obtain ⟨h,i,j⟩ := equal_counts (f := Equiv.refl _) (a := t) (fun _ _ => Iff.rfl) a
    simp [balanced,degrees,h,i,j]
  intro a
  simp only [balanced,degrees,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨s,k,e⟩ := classify t a.1.1 a.1.2 a.2
  letI := groupLaw s
  have g (x y : Board) : table t (skew k x) (skew k y) =
      table t (skew k 1) (skew k (x⁻¹*y)) := e x y
  intro i j
  obtain ⟨x,rfl⟩ := (skew k).surjective i
  obtain ⟨y,rfl⟩ := (skew k).surjective j
  let b := (skew k).permCongr (Equiv.mulLeft (y*x⁻¹))
  have h (u) : b (skew k u) = skew k (y*x⁻¹*u) := by simp [b]
  refine ⟨⟨b,?_⟩,show b (skew k x) = _ by rw [h,inv_mul_cancel_right]⟩
  intro u v
  obtain ⟨z,rfl⟩ := (skew k).surjective u
  obtain ⟨w,rfl⟩ := (skew k).surjective v
  dsimp only
  rw [h,h,g z w,g (y*x⁻¹*z) (y*x⁻¹*w)]
  simp [mul_assoc]

end Six

end Cayley.Small

end
end Xu
