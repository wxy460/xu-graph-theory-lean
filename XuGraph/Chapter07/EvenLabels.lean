import XuGraph.Chapter07.EvenDegrees

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

def rot (a b c : V) (d : a ≠ b) (f : b ≠ c) : alternatingGroup V :=
  ⟨swap a b * swap b c,mul_mem_alternatingGroup_of_isSwap ⟨a,b,d,rfl⟩ ⟨b,c,f,rfl⟩⟩

namespace Figure721

abbrev Group3 := alternatingGroup (Fin 3)
abbrev Group4 := alternatingGroup (Fin 4)

def r : Group3 := rot 0 1 2 (by decide) (by decide)
def u : Group4 := rot 0 1 2 (by decide) (by decide)
def v : Group4 := rot 0 1 3 (by decide) (by decide)
def t : Group4 := ⟨swap 0 1 * swap 2 3,mul_mem_alternatingGroup_of_isSwap
  ⟨0,1,by decide,rfl⟩ ⟨2,3,by decide,rfl⟩⟩

def small (i : Fin 3) : Group3 := ([1,r,r⁻¹] : List Group3).get i

def name (i : Fin 12) : Group4 :=
  ([1,u,u⁻¹,t,u * v⁻¹,u⁻¹ * v,v,u * t,u⁻¹ * v⁻¹,v⁻¹,u⁻¹ * t,u * v] : List Group4).get i

def generator (i : Fin 5) : Group4 :=
  ([u,u⁻¹,t,v,v⁻¹] : List Group4).get i

def next (i : Fin 12) (j : Fin 5) : Fin 12 :=
  (([[1,2,3,6,9],
    [2,0,7,11,4],
    [0,1,10,5,8],
    [5,4,0,10,7],
    [3,5,6,1,11],
    [4,3,9,8,2],
    [8,7,4,9,0],
    [6,8,1,3,10],
    [7,6,11,2,5],
    [10,11,5,0,6],
    [11,9,2,7,3],
    [9,10,8,4,1]] : List (List (Fin 12))).get i).getD j.val 0

def figures {n : ℕ} (g : alternatingGroup (Fin n)) : List ℕ :=
  List.ofFn fun x => (g.val x).val + 1

theorem smallLabels : List.ofFn (fun i => figures (small i)) =
    [[1,2,3],[2,3,1],[3,1,2]] := by decide +kernel

theorem labels : List.ofFn (fun i => figures (name i)) =
    [[1,2,3,4],
     [2,3,1,4],
     [3,1,2,4],
     [2,1,4,3],
     [4,2,1,3],
     [1,4,2,3],
     [2,4,3,1],
     [3,2,4,1],
     [4,3,2,1],
     [4,1,3,2],
     [1,3,4,2],
     [3,4,1,2]] := by decide +kernel

theorem three : Function.Bijective small := by
  have h : ∀ i j, (∀ x, (small i).val x = (small j).val x) → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j w => h i j fun x => by rw [w], by rw [card_alternatingGroup,Fintype.card_fin];rfl⟩

theorem four : Function.Bijective name := by
  have h : ∀ i j, (∀ x, (name i).val x = (name j).val x) → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j w => h i j fun x => by rw [w], by rw [card_alternatingGroup,Fintype.card_fin,Fintype.card_fin];rfl⟩

theorem products (i : Fin 12) (j : Fin 5) : name i * generator j = name (next i j) := by
  apply Subtype.ext
  apply Perm.ext
  intro x
  revert i j x
  decide +kernel

theorem triangle (i : Fin 3) :
    small i * r = small (i+1) ∧ small i * r⁻¹ = small (i+2) := by
  constructor <;> apply Subtype.ext <;> apply Perm.ext <;> intro x <;> revert i x <;> decide +kernel

end Figure721

end Alternating

end Cayley

end
end Xu
