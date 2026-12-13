import XuGraph.Chapter07.BoxProfiles

namespace Xu
section
namespace Boxes.Counter

open Finset

def chosen (k : Fin 256) : Finset Node := univ.filter fun p => k.val.testBit (code p).val

theorem marked (k : Fin 256) (a : Node) : a ∈ chosen k ↔ k.val.testBit (code a).val := by
  simp [chosen]

theorem read_codes : Function.Bijective chosen := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Node,Fintype.card_finset]⟩
  intro k l h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases s : i < 8
  · obtain ⟨a,r⟩ := positions.surjective ⟨i,s⟩
    have t := Finset.ext_iff.mp h a
    rw [marked,marked,r] at t
    exact Bool.eq_iff_iff.mpr t
  have e : 256 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (k.isLt.trans_le e),Nat.testBit_lt_two_pow (l.isLt.trans_le e)]

theorem covered (A : Finset Node) (a : A.Nonempty) (b : A ≠ univ) :
    ∃! k : Fin 256, k.val ∈ profiles ∧ chosen k = A := by
  obtain ⟨k,rfl⟩ := read_codes.surjective A
  have l : k ≠ 0 := by
    rintro rfl
    exact a.ne_empty (by decide +kernel)
  have h : k ≠ 255 := by
    rintro rfl
    exact b (by decide +kernel)
  refine ⟨k,⟨?_,rfl⟩,fun i t => read_codes.injective t.2⟩
  exact List.mem_map.mpr ⟨k.val-1,List.mem_range.mpr (by omega),by omega⟩

theorem listed (k : Fin 256) (a : Node) :
    (code a).val ∈ selected k.val ↔ a ∈ chosen k := by
  simp [selected,marked,(code a).isLt]

theorem leaves (k : Fin 256) (a b : Node) :
    ((code a).val,(code b).val) ∈ crossings k.val ↔
      a ∈ chosen k ∧ b ∉ chosen k ∧ Q.Arc a b := by
  simp [crossings,List.mem_flatMap,listed,moves,marked]
  tauto

theorem frontier (k : Fin 256) (b : Node) :
    (code b).val ∈ border k.val ↔ b ∈ Q.fringe (chosen k) := by
  rw [border,List.mem_eraseDups,List.mem_map,DGraph.mem_fringe]
  constructor
  · rintro ⟨⟨i,j⟩,h,he⟩
    change j = (code b).val at he
    subst j
    obtain ⟨u,t,r⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,e⟩ := List.mem_map.mp r
    have g : i < 8 := (show u = i from congrArg Prod.fst e) ▸ List.mem_range.mp (List.mem_filter.mp t).1
    obtain ⟨a,w⟩ := positions.surjective ⟨i,g⟩
    have z := (leaves k a b).mp (by rwa [w])
    exact ⟨z.2.1,a,z.1,z.2.2⟩
  rintro ⟨i,a,j,t⟩
  exact ⟨_,(leaves k a b).mpr ⟨j,i,t⟩,rfl⟩

theorem beyond (k : Fin 256) (a : Node) :
    (code a).val ∈ outer k.val ↔ a ∉ chosen k ∧ a ∉ Q.fringe (chosen k) := by
  simp [outer,(code a).isLt,frontier,marked]

end Boxes.Counter

end
end Xu
