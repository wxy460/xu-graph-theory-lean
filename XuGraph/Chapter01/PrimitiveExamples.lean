import XuGraph.Chapter01.ExtremalPowers

namespace Xu.PrimitiveExamples
open Matrices Matrix

variable {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℕ)

def realMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℕ) :=
  N.map (Nat.castRingHom ℝ)

omit [NeZero n] in
theorem nonnegative : Nonnegative (realMatrix M) := fun i j => Nat.cast_nonneg (M i j)

theorem power (k : ℕ) : (associated (realMatrix M)).AllAt k ↔ ∀ i j, 0 < (M^k) i j := by
  rw [← positive_iff _ (nonnegative M) (associated_matches _),realMatrix,← Matrix.map_pow]
  exact forall_congr' fun _ => forall_congr' fun _ => Nat.cast_pos

theorem periodic {d : ℕ} (c : Fin n → ℕ) (x y : Fin n) (ne : c x ≠ c y)
    (step : ∀ i j, 0 < M i j → c j = (c i + 1) % d) :
    ¬ Primitive (realMatrix M) := by
  rw [primitive_iff _ (nonnegative M) (associated_matches _)]
  let D := associated (realMatrix M)
  have go (k : ℕ) (i j : Fin n) (h : D.WalkAt i j (k+1)) : c j = (c i+(k+1))%d := by
    induction k generalizing i with
    | zero =>
      have a := (associated_matches _ _ _).mpr (D.walk_one.mp h)
      exact step _ _ (Nat.cast_pos.mp a)
    | succ k ih =>
      obtain ⟨z,a,w⟩ := D.walk_succ.mp h
      rw [ih _ w,step i z (Nat.cast_pos.mp ((associated_matches _ _ _).mpr a)),
        Nat.mod_add_mod,add_assoc,add_comm 1]
  rintro ⟨k,pos,h⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact ne ((go k x x (h _ _)).trans (go k x y (h _ _)).symm)

def triangle : Matrix (Fin 3) (Fin 3) ℕ := !![0,1,0;0,0,1;1,0,0]

theorem triangle_powers :
    triangle^2 = !![0,0,1;1,0,0;0,1,0] ∧ triangle^3 = 1 ∧ triangle^4 = triangle := by
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;> decide +kernel

theorem triangle_imprimitive : ¬Primitive (realMatrix triangle) :=
  periodic triangle (d := 3) Fin.val 0 1 (by decide) (by decide +kernel)

def figure165 : Matrix (Fin 4) (Fin 4) ℕ := !![1,1,0,0;0,0,1,1;0,0,0,1;1,1,0,0]

theorem figure165_powers :
    figure165^2 = !![1,1,1,1;1,1,0,1;1,1,0,0;1,1,1,1] ∧
    figure165^3 = !![2,2,1,2;2,2,1,1;1,1,1,1;2,2,1,2] := by
  constructor <;> apply Matrix.ext <;> decide +kernel

theorem figure165_exponent :
    Primitive (realMatrix figure165) ∧ exponent (realMatrix figure165) = 3 := by
  let D := associated (realMatrix figure165)
  have h : D.AllAt 3 := (power _ _).mpr (by decide +kernel)
  have e : ¬ D.AllAt 2 := fun a => (by decide +kernel : ¬0 < (figure165^2) 2 2)
    ((power _ _).mp a 2 2)
  rw [primitive_iff _ (nonnegative _) (associated_matches _),
    exponent_eq _ (nonnegative _) (associated_matches _)]
  exact ⟨⟨3,by decide,h⟩,D.exponent_eq (by decide) h (fun _ => e)⟩

def exerciseA : Matrix (Fin 4) (Fin 4) ℕ := !![0,1,0,0;1,0,1,0;0,0,0,1;1,0,0,0]
def exerciseB : Matrix (Fin 4) (Fin 4) ℕ := !![0,1,0,0;0,0,1,0;1,0,0,1;1,1,0,0]

theorem exerciseA_imprimitive : ¬Primitive (realMatrix exerciseA) :=
  periodic exerciseA (d := 2) (fun i => i.val%2) 0 1 (by decide) (by decide +kernel)

theorem exerciseB_eq : realMatrix exerciseB = ExtremalPowers.B 2 := by
  have h : ∀ i j, exerciseB i j = (ExtremalPowers.entries 2 true i j).toNat := by decide +kernel
  ext i j
  change (exerciseB i j : ℝ) = if ExtremalPowers.entries 2 true i j then 1 else 0
  rw [h]
  cases ExtremalPowers.entries 2 true i j <;> simp

theorem exerciseB_exponent :
    Primitive (realMatrix exerciseB) ∧ exponent (realMatrix exerciseB) = 9 := by
  rw [exerciseB_eq]
  exact ExtremalPowers.exponent_B 2

end Xu.PrimitiveExamples
