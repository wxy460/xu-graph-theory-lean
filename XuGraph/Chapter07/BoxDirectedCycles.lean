import XuGraph.Chapter07.OrientedCycleGroup
import XuGraph.Chapter01.HamiltonOrbit
import XuGraph.Chapter01.Cartesian
import Mathlib.Data.Nat.ModEq

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

open Decision DGraph
open scoped Fin.NatCast

theorem cycle_hamilton (m : ℕ) : (DGraph.cycleGraph m).Hamiltonian := by
  apply (directed _).mpr
  refine Runs.tour (f := fun i => i+1) ⟨?_,fun i => (ring_arc i _).mpr rfl⟩
  intro a b
  have d : (cycleGraph m).Strong := (cycleGraph m).diameter_finite.mp (by rw [cycle_diameter];simp)
  exact Relation.ReflTransGen.mono (fun i j => (ring_arc i j).mp) (d a b)

theorem keeps {A : Type*} {f : V → V} (t : Orbit f) (p : V → A)
    (h : ∀ x, p (f x) = p x) (a b : V) : p a = p b := by
  have k := t a b
  induction k with
  | refl => rfl
  | tail _ e ih => exact ih.trans ((h _).symm.trans (congrArg p e))

abbrev Torus (m n : ℕ) := Fin (m+2) × Fin (n+2)
def along (a : Torus m n) : Torus m n := (a.1+1,a.2)
def up (a : Torus m n) : Torus m n := (a.1,a.2+1)

theorem torus_step (x y : Torus m n) :
    ((cycleGraph (m+1)).cartesian (cycleGraph (n+1))).Arc x y ↔ y = along x ∨ y = up x := by
  rw [DGraph.cartesian_arc,ring_arc,ring_arc,eq_comm (a := y),eq_comm (a := y)]
  simp [along,up,Prod.ext_iff]

theorem constant (c : Nat.Coprime (m+2) (n+2)) {f : Torus m n → Torus m n}
    (inj : Function.Injective f) (s : ∀ x, f x = along x ∨ f x = up x)
    {x : Torus m n} (a : f x = along x) (y : Torus m n) : f y = along y := by
  have step (i : Fin (m+2)) (j : Fin (n+2)) (h : f (i,j) = along (i,j)) :
      f (i+1,j-1) = along (i+1,j-1) := by
    rcases s (i+1,j-1) with u|u
    · exact u
    have e := inj ((h.trans (show along (i,j) = up (i+1,j-1) by simp [along,up])).trans u.symm)
    have no := congrArg Prod.fst e
    simp at no
  have iter (k : ℕ) :
      f (x.1+(k : Fin (m+2)),x.2-(k : Fin (n+2))) =
        along (x.1+(k : Fin (m+2)),x.2-(k : Fin (n+2))) := by
    induction k with
    | zero => simpa using a
    | succ k ih => rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,← sub_sub];exact step _ _ ih
  obtain ⟨k,j,l⟩ := Nat.chineseRemainder c (y.1-x.1).val (x.2-y.2).val
  have r : (k : Fin (m+2)) = y.1 - x.1 := Fin.ext ((show k % (m+2) = _ % (m+2) from j).trans (Nat.mod_eq_of_lt (Fin.isLt _)))
  have t : (k : Fin (n+2)) = x.2 - y.2 := Fin.ext ((show k % (n+2) = _ % (n+2) from l).trans (Nat.mod_eq_of_lt (Fin.isLt _)))
  simpa [r,t,add_sub_cancel,sub_sub_cancel] using iter k

theorem directed_counter (c : Nat.Coprime (m+2) (n+2)) :
    (cycleGraph (m+1)).Hamiltonian ∧ (cycleGraph (n+1)).Hamiltonian ∧
    ¬((cycleGraph (m+1)).cartesian (cycleGraph (n+1))).Hamiltonian := by
  refine ⟨cycle_hamilton _,cycle_hamilton _,fun a => ?_⟩
  obtain ⟨f,t,h⟩ := ((directed _).mp a).runs
  have s (x : Torus m n) := (torus_step x _).mp (h x)
  by_cases e : ∃ x, f x = along x
  · obtain ⟨x,i⟩ := e
    have r := keeps t Prod.snd (fun z => by rw [constant c t.bijective.1 s i z];rfl)
      (0,0) (0,1)
    exact zero_ne_one r
  have r := keeps t Prod.fst (fun z => by rw [(s z).resolve_left (fun b => e ⟨z,b⟩)];rfl)
    (0,0) (1,0)
  exact zero_ne_one r

theorem smallest_torus : (cycleGraph 1).Hamiltonian ∧ (cycleGraph 2).Hamiltonian ∧
    ¬((cycleGraph 1).cartesian (cycleGraph 2)).Hamiltonian :=
  directed_counter (m := 0) (n := 1) (by decide)

end Boxes

end
end Xu
