import XuGraph.Chapter07.CayleyColor

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley


namespace Six
abbrev Sym := Equiv.Perm (Fin 3)
def a : Sym := Equiv.swap 0 1
def b : Sym := a * Equiv.swap 1 2
def element (k : Fin 6) : Sym := ([1,a,b,b*b,a*b,b*a] : List Sym).get k

def S : Finset Sym := {a,b}
def T : Finset Sym := {b}

theorem distinct : Function.Injective element := by
  have h : ∀ i j, (∀ k, element i k = element j k) → i = j := by decide +kernel
  exact fun i j e => h i j fun k => DFunLike.congr_fun e k

def numbering : Fin 6 ≃ Sym := Equiv.ofBijective element
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨distinct,by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin];rfl⟩)

theorem inputs : 1 ∉ S ∧ 1 ∉ T ∧ S.card = 2 ∧ T.card = 1 := by
  have u : (1 : Sym) ≠ a := distinct.ne (by decide : (0 : Fin 6) ≠ 1)
  have v : (1 : Sym) ≠ b := distinct.ne (by decide : (0 : Fin 6) ≠ 2)
  have w : a ≠ b := distinct.ne (by decide : (1 : Fin 6) ≠ 2)
  simp [S,T,u,v,w]

def mulA (k : Fin 6) : Fin 6 := ([1,0,5,4,3,2] : List (Fin 6)).get k
def mulB (k : Fin 6) : Fin 6 := ([2,4,3,0,5,1] : List (Fin 6)).get k

theorem table (i : Fin 6) : element i * a = element (mulA i) ∧ element i * b = element (mulB i) := by
  constructor <;> ext k <;> revert i k <;> decide +kernel

theorem figure716 (i j : Fin 6) :
    ((digraph S).Arc (element i) (element j) ↔ j = mulA i ∨ j = mulB i) ∧
    ((digraph T).Arc (element i) (element j) ↔ j = mulB i) := by
  simp [outgoing,S,T,(table i).1,(table i).2,distinct.eq_iff]

theorem gen : Generates S := by
  let H := Subgroup.closure (S : Set Sym)
  have u : a ∈ H := Subgroup.subset_closure (show a ∈ S by simp [S])
  have v : b ∈ H := Subgroup.subset_closure (show b ∈ S by simp [S])
  apply top_unique
  intro p _
  obtain ⟨i,rfl⟩ := numbering.surjective p
  change element i ∈ H
  fin_cases i
  · exact H.one_mem
  · exact u
  · exact v
  · exact H.mul_mem v v
  · exact H.mul_mem u v
  exact H.mul_mem v u

theorem strong : (digraph S).Strong := (strong_iff S).mpr gen

theorem split : ¬(digraph T).Strong := by
  let U : Set Sym := {p | ∃ i : Fin 6, element i = p ∧ (i = 0 ∨ i = 2 ∨ i = 3)}
  have e : a ∉ U := by
    rintro ⟨i,h,l⟩
    have := distinct (show element i = element 1 from h)
    omega
  intro m
  obtain ⟨⟨p,q⟩,⟨i,h,l⟩,v⟩ := (digraph T).strong_iff_cut.mp m U ⟨1,0,rfl,.inl rfl⟩ ⟨a,e⟩
  have t : q.val = b := mem_singleton.mp q.property
  apply v
  refine ⟨mulB i,?_,?_⟩
  · change element (mulB i) = p * q.val
    change element i = p at h
    rw [← (table i).2,t,h]
  rcases l with (rfl|rfl|rfl) <;> decide

theorem not_gen : ¬ Generates T := fun g => split ((strong_iff T).mpr g)

theorem example_word : element 2 * b = element 3 ∧ element 3 * a = element 4 ∧
    element 4 = element 2 * b * a ∧
    (digraph S).Arc (element 2) (element 3) ∧ (digraph S).Arc (element 3) (element 4) :=
  ⟨(table 2).2,(table 3).1,(table 3).1.symm,(figure716 _ _).1.mpr (.inr rfl),
    (figure716 _ _).1.mpr (.inl rfl)⟩

theorem example_phi : phi Sym a ∈ colorGroup S := left_color S ⟨a,rfl⟩

def mul (i j : Fin 6) : Fin 6 :=
  (([[0,1,2,3,4,5],
      [1,0,4,5,2,3],
      [2,5,3,0,1,4],
      [3,4,0,2,5,1],
      [4,3,5,1,0,2],
      [5,2,1,4,3,0]] :
    List (List (Fin 6))).get i).getD j 0

theorem mul_eq (i j : Fin 6) : element (mul i j) = element i * element j := by
  ext k
  revert i j k
  decide +kernel

theorem translated (i j k : Fin 6) :
    mul i (mul j k) = mul (mul i j) k := by
  apply distinct
  simp only [mul_eq,mul_assoc]


def spin (i : Fin 6) : Fin 6 := ([0,4,2,3,5,1] : List (Fin 6)).get i

def turn : Equiv.Perm Sym :=
  (numbering.symm.trans (Equiv.ofBijective spin
    (Finite.injective_iff_bijective.mp (by unfold Function.Injective; decide +kernel)))).trans numbering

theorem turn_apply (i : Fin 6) : turn (element i) = element (spin i) := by
  change numbering (spin (numbering.symm (numbering i))) = _
  rw [numbering.symm_apply_apply];rfl

theorem turn_color : turn ∈ colorGroup T := by
  intro x t h
  obtain ⟨i,rfl⟩ := numbering.surjective x
  obtain rfl : t = b := mem_singleton.mp h
  change turn (element i * b) = turn (element i) * b
  rw [(table i).2,turn_apply,turn_apply,(table _).2]
  congr 1
  revert i
  decide +kernel

theorem turn_not_left : turn ∉ leftGroup Sym := by
  rintro ⟨g,e⟩
  have h : g * 1 = (1 : Sym) := (DFunLike.congr_fun e (element 0)).trans (turn_apply 0)
  rw [mul_one] at h
  subst g
  rw [map_one] at e
  exact distinct.ne (by decide : (1 : Fin 6) ≠ 4)
    ((DFunLike.congr_fun e (element 1)).trans (turn_apply 1))

theorem larger : leftGroup Sym < colorGroup T :=
  lt_of_le_not_ge (left_color _) (fun h => turn_not_left (h turn_color))


end Six

end Cayley

end
end Xu
