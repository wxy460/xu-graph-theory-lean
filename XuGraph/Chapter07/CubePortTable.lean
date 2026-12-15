import XuGraph.Chapter07.CubePortChange
import XuGraph.Chapter07.LocalDistance

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

namespace Example

theorem near (c : Bool) (p q : V) (k : ℕ) :
    q ∈ ball c p k ↔ (product c).distance p q ≤ k := by
  rw [ball,List.mem_toFinset,LocalReach.distance (adjacency c)]

def number (v : Word 4) : Fin 16 :=
  ⟨(v 0).toNat+2*(v 1).toNat+4*(v 2).toNat+8*(v 3).toNat,by
    have := Bool.toNat_le (v 0)
    have := Bool.toNat_le (v 1)
    have := Bool.toNat_le (v 2)
    have := Bool.toNat_le (v 3)
    omega⟩

def word (k : Fin 16) : Word 4 := fun i => k.val.testBit i.val

theorem read : ∀ k, number (word k) = k := by decide +kernel

def coding : Fin 16 ≃ Word 4 := Equiv.ofBijective word
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Function.LeftInverse.injective read,by simp [Word]⟩)

theorem write (v : Word 4) : word (number v) = v := by
  obtain ⟨k,rfl⟩ := coding.surjective v
  change word (number (word k)) = word k
  rw [read]

def outer (c : Bool) (k : Fin 16) (i : Fin 4) : Fin 16 × Fin 4 :=
  let q := beyond (order c) (word k,i)
  (number q.1,q.2)

theorem outer_spec (c : Bool) (k : Fin 16) (i : Fin 4) :
    Replacement.next (ports (order c)) (word k,i) =
      (word (outer c k i).1,(outer c k i).2) := by
  rw [beyond_eq]
  simp only [outer,write]

def endpoints (c : Bool) : List (List (ℕ × ℕ)) :=
  (List.finRange 16).map fun k => (List.finRange 4).map fun i =>
    ((outer c k i).1.val,(outer c k i).2.val)

theorem entry (c : Bool) (k : Fin 16) (i : Fin 4) :
    ((endpoints c)[k.val]?).bind (·[i.val]?) =
      some ((outer c k i).1.val,(outer c k i).2.val) := by
  simp [endpoints,k.isLt,i.isLt]
  exact ⟨rfl,rfl⟩

end Example

end CubeRoutes

end
end Xu
