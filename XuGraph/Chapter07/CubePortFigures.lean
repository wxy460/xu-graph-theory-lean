import XuGraph.Chapter07.CubePortHierarchy
import XuGraph.Chapter07.CubePortTable

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def digits {r k : ℕ} (read : Fin k → Word r) (write : Word r → Fin k)
    (left : ∀ v, write (read v) = v) (size : k = 2^r) : Fin k ≃ Word r where
  toFun := read
  invFun := write
  left_inv := left
  right_inv v := by
    have b := (Fintype.bijective_iff_injective_and_card read).mpr
      ⟨Function.LeftInverse.injective left,by simp [Word,size]⟩
    obtain ⟨i,rfl⟩ := b.surjective v
    rw [left]

def short : Fin 4 ≃ Word 2 :=
  digits (fun v i => v.val.testBit i.val)
    (fun b => ⟨(b 0).toNat+2*(b 1).toNat,by
      have := Bool.toNat_le (b 0)
      have := Bool.toNat_le (b 1)
      omega⟩) (by decide +kernel) rfl

def three : Fin 8 ≃ Word 3 :=
  digits (fun v i => v.val.testBit i.rev.val)
    (fun b => ⟨4*(b 0).toNat+2*(b 1).toNat+(b 2).toNat,by
      have := Bool.toNat_le (b 0)
      have := Bool.toNat_le (b 1)
      have := Bool.toNat_le (b 2)
      omega⟩) (by decide +kernel) rfl

def four : Fin 16 ≃ Word 4 := digits Example.word Example.number Example.read rfl

def figure728 := hierarchy (m := 2) short.symm

theorem six : HasModel figure728.Adj ∧ figure728.Connected ∧ figure728.Simple ∧
    figure728.Regular 3 ∧ figure728.order = 64 :=
  ⟨problem747b _,hierarchy_facts _⟩

abbrev Index (k r : ℕ) := Fin k × Fin r

def neighbors727 (p : Index 8 3) : List (Index 8 3) :=
  [(p.1,p.2+1),(p.1,p.2-1),(three.symm (flip p.2 (three p.1)),p.2)]

def neighbors728 (p : Index 16 4) : List (Index 16 4) :=
  [(p.1,short.symm (flip 0 (short p.2))),(p.1,short.symm (flip 1 (short p.2))),
    (four.symm (flip p.2 (four p.1)),p.2)]

theorem check727 (p q : Index 8 3) :
    (CCC 0).Adj (three p.1,p.2) (three q.1,q.2) ↔ q ∈ neighbors727 p := by
  obtain ⟨a,i⟩ := p
  obtain ⟨b,j⟩ := q
  simp only [ccc_adj,neighbors727,three.apply_eq_iff_eq,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq,Equiv.eq_symm_apply,eq_sub_iff_add_eq]
  grind

theorem check728 (p q : Index 16 4) :
    figure728.Adj (four p.1,short p.2) (four q.1,short q.2) ↔ q ∈ neighbors728 p := by
  obtain ⟨a,i⟩ := p
  obtain ⟨b,j⟩ := q
  simp only [figure728,hierarchy_adj,neighbors728,four.apply_eq_iff_eq,short.apply_eq_iff_eq,
    Equiv.symm_apply_apply,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Equiv.eq_symm_apply,
    Fin.exists_fin_two]
  grind

def table {k r : ℕ} (f : Index k r → List (Index k r)) :=
  (List.finRange k).map fun v => (List.finRange r).map fun i =>
    (f (v,i)).map fun q => (q.1.val,q.2.val)

theorem read_table {k r : ℕ} (f : Index k r → List (Index k r)) (p : Index k r) :
    ((table f)[p.1.val]?).bind (·[p.2.val]?) =
      some ((f p).map fun q => (q.1.val,q.2.val)) := by
  simp [table,p.1.isLt,p.2.isLt]

end Network

end CubeRoutes

end
end Xu
