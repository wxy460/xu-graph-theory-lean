import XuGraph.Chapter07.CayleyMinimal
import XuGraph.Chapter07.AtomBounds

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Four

abbrev Sym := Equiv.Perm (Fin 4)

def a : Sym := Equiv.swap 0 1
def b : Sym := Equiv.swap 0 2 * Equiv.swap 2 3
def c : Sym := a*b

def S : Finset Sym := {a,b,c}
def F : Finset Sym := {1,a}
def D := digraph S

def word (i : Fin 24) : List Sym :=
  ([[],
    [a],
    [b],
    [c],
    [b,a],
    [b,b],
    [b,c],
    [c,a],
    [c,b],
    [c,c],
    [b,b,a],
    [b,b,c],
    [b,c,a],
    [b,c,b],
    [b,c,c],
    [c,b,c],
    [c,c,a],
    [c,c,b],
    [b,b,c,a],
    [b,b,c,c],
    [b,c,b,c],
    [c,b,c,a],
    [c,b,c,c],
    [c,c,b,c]] : List (List Sym)).get i

def element (i : Fin 24) := (word i).prod

def next (i : Fin 24) : Fin 24 × Fin 24 × Fin 24 :=
  ([(1,2,3),(0,3,2),(4,5,6),(7,8,9),(2,6,5),(10,0,11),
    (12,13,14),(3,9,8),(14,1,15),(16,17,10),(5,11,0),(18,16,19),
    (6,14,13),(19,4,20),(8,15,1),(21,12,22),(9,10,17),(22,7,23),
    (11,19,16),(13,20,4),(23,18,21),(15,22,12),(17,23,7),(20,21,18)] : List (Fin 24 × Fin 24 × Fin 24)).get i

set_option maxHeartbeats 1600000 in
theorem distinct : Function.Injective element := by
  have h : ∀ i j, (∀ k, element i k = element j k) → i = j := by decide +kernel
  exact fun i j e => h i j fun k => DFunLike.congr_fun e k

def numbering : Fin 24 ≃ Sym := Equiv.ofBijective element
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨distinct,by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin];rfl⟩)

theorem base : element 0 = 1 ∧ element 1 = a ∧ element 2 = b ∧ element 3 = c :=
  ⟨rfl,mul_one a,mul_one b,mul_one c⟩

theorem table (i : Fin 24) :
    element i * a = element (next i).1 ∧ element i * b = element (next i).2.1 ∧
    element i * c = element (next i).2.2 := by
  refine ⟨?_,?_,?_⟩ <;> ext k <;> revert i k <;> decide +kernel

theorem exclusion : 1 ∉ S := by
  unfold S
  rw [← base.1,← base.2.1,← base.2.2.1,← base.2.2.2]
  simp only [mem_insert,mem_singleton,distinct.eq_iff]
  decide

theorem sizes : S.card = 3 ∧ F.card = 2 := by
  unfold S F
  rw [← base.1,← base.2.1,← base.2.2.1,← base.2.2.2]
  have u := distinct.ne (by decide : (0 : Fin 24) ≠ 1)
  have v := distinct.ne (by decide : (1 : Fin 24) ≠ 2)
  have w := distinct.ne (by decide : (1 : Fin 24) ≠ 3)
  have r := distinct.ne (by decide : (2 : Fin 24) ≠ 3)
  simp [u,v,w,r]

theorem arcs (i j : Fin 24) : D.Arc (element i) (element j) ↔
    j = (next i).1 ∨ j = (next i).2.1 ∨ j = (next i).2.2 := by
  simp [D,outgoing,S,(table i).1,(table i).2.1,(table i).2.2,distinct.eq_iff]

theorem gen : Generates S := by
  apply top_unique
  intro x _
  obtain ⟨i,rfl⟩ := numbering.surjective x
  have h : ∀ s ∈ word i, s ∈ S := by
    fin_cases i <;> simp [word,S]
  exact Subgroup.list_prod_mem _ (l := word i) fun s j => Subgroup.subset_closure (h s j)

theorem strong : D.Strong := (strong_iff S).mpr gen

end Four

end Cayley

end
end Xu
