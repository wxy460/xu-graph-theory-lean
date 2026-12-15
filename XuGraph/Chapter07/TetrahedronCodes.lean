import XuGraph.Chapter07.TetrahedronMasks

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

namespace Figure726

def chosen (k : Fin 4096) : Finset T := univ.filter (fun p => k.val.testBit (index p).val)

theorem marked (k : Fin 4096) (a : T) : a ∈ chosen k ↔ k.val.testBit (index a).val := by
  simp [chosen]

theorem read_codes : Function.Bijective chosen := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [T,A,B,Fintype.card_finset]⟩
  intro k l h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases s : i < 12
  · obtain ⟨a,r⟩ := numbering_order.surjective ⟨i,s⟩
    have t := Finset.ext_iff.mp h a
    rw [marked,marked,r] at t
    exact Bool.eq_iff_iff.mpr t
  have e : 4096 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (i := 12) (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (k.isLt.trans_le e),Nat.testBit_lt_two_pow (l.isLt.trans_le e)]

theorem covered (U : Finset T) (a : U.Nonempty) (b : (3,2) ∉ U) :
    ∃! k : Fin 4096, 1 ≤ k.val ∧ k.val < 2048 ∧ chosen k = U := by
  obtain ⟨k,rfl⟩ := read_codes.surjective U
  have l : k ≠ 0 := by
    rintro rfl
    exact a.ne_empty (by decide +kernel)
  rw [marked] at b
  change ¬k.val.testBit 11 at b
  rw [Nat.testBit] at b
  refine ⟨k,⟨?_,?_,rfl⟩,fun i t => read_codes.injective t.2.2⟩
  · omega
  simp only [Nat.shiftRight_eq_div_pow] at b
  norm_num at b
  omega

theorem minimal_iff (k : ℕ) (l : k < 2048) : k ∈ minima ↔ (crossing k).length = 3 := by
  simp only [minima,List.mem_flatMap,List.mem_range,best,List.mem_filter,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨_,_,_,t⟩
    exact t
  intro h
  exact ⟨k/64,by omega,⟨k%64,by omega,by omega⟩,h⟩

end Figure726

end Replacement

end
end Xu
