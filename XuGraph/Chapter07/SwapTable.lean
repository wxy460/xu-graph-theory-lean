import XuGraph.Chapter07.SwapIsomorphism
import XuGraph.Chapter07.CayleyFour

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

namespace Table

def edge (i : Fin 6) : Fin 4 × Fin 4 :=
  ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Fin 4 × Fin 4)).get i

def step (i : Fin 6) := swap (edge i).1 (edge i).2

theorem ordered (i : Fin 6) : (edge i).1 < (edge i).2 := by revert i;decide +kernel

theorem swaps (i : Fin 6) : (step i).IsSwap := ⟨_,_,(ordered i).ne,rfl⟩

theorem all_steps (p : Four.Sym) : p.IsSwap ↔ ∃ i, step i = p := by
  constructor
  · rintro ⟨x,y,d,rfl⟩
    have l : ∀ x y : Fin 4, x ≠ y → ∃ i, edge i = (x,y) ∨ edge i = (y,x) := by decide +kernel
    obtain ⟨i,e|e⟩ := l x y d <;> exact ⟨i,by simp [step,e,swap_comm]⟩
  rintro ⟨i,rfl⟩
  exact swaps i

def digits (p : Four.Sym) := List.ofFn fun x => (p x).val + 1

theorem digits_inj : Function.Injective digits := by
  intro p q e
  ext k
  exact Nat.add_right_cancel (congrFun (List.ofFn_injective e) k)

def row (i : Fin 24) := digits (Four.element i) ::
  List.ofFn (fun j => digits (Four.element i * step j))

theorem first (i : Fin 24) : (row i).head? = some (digits (Four.element i)) := rfl

theorem table (i : Fin 24) (j : Fin 6) (q : Four.Sym) :
    (row i)[j.val+1]? = some (digits q) ↔ Four.element i * step j = q := by
  fin_cases j <;> simp [row,digits_inj.eq_iff]

def options (m : Fin 64) := (List.finRange 6).filter fun i => m.val.testBit i.val

theorem full : (List.ofFn options).Nodup ∧ ∀ m, (options m).Nodup := by decide +kernel

theorem complete (S : Finset Four.Sym) (a : Only S) :
    ∃ m, ∀ q, q ∈ S ↔ ∃ j ∈ options m, step j = q := by
  let bits (m : Fin 64) (j : Fin 6) := m.val.testBit j.val
  have p : Function.Injective bits := by
    have u : ∀ m n : Fin 64, (∀ j : Fin 6, m.val.testBit j.val = n.val.testBit j.val) → m = n := by
      decide +kernel
    exact fun i j e => u i j (congrFun e)
  have b : Function.Bijective bits := (Fintype.bijective_iff_injective_and_card bits).mpr
    ⟨p,by simp⟩
  obtain ⟨m,h⟩ := b.2 (fun j => decide (step j ∈ S))
  have em (j : Fin 6) : j ∈ options m ↔ step j ∈ S := by
    have t := congrFun h j
    simp [options,show m.val.testBit j.val = _ from t]
  refine ⟨m,fun q => ⟨fun i => ?_,?_⟩⟩
  · obtain ⟨j,rfl⟩ := (all_steps q).mp (a _ i)
    exact ⟨j,(em _).mpr i,rfl⟩
  rintro ⟨j,k,rfl⟩
  exact (em _).mp k

end Table

end Swaps

end Cayley

end
end Xu
