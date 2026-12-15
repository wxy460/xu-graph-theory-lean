import XuGraph.Chapter06.ThreeResidue

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
variable {L M : Multiset (Sym2 V)} {D H : Multiset (V × V)}
open DGraph.Six
variable {E : Type*} {G : UGraph V E} {F : DGraph V E} {I : Finset E}

def pack (G : UGraph V E) (I : Finset E) := I.val.map G.ends

theorem packed_width [Fintype E] (G : UGraph V E) (A : Finset V) :
    width (pack G univ) A = #(G.cutFin A) := by
  rw [width,pack,Multiset.map_map,← sum_eq_multiset_sum]
  have h : ∀ i, (crosses A ∘ G.ends) i = if i ∈ G.cutFin A then 1 else 0 := by
    intro i
    obtain ⟨x,y,r⟩ : ∃ x y, G.ends i = s(x,y) := by
      induction G.ends i using Sym2.inductionOn with
      | _ x y => exact ⟨x,y,rfl⟩
    simp only [Function.comp_apply,G.mem_cutFin,G.sides r,r,crosses_mk,mem_coe]
    split <;> simp_all
  simp_rw [h]
  rw [sum_ite_mem]
  simp

theorem raise_one [DecidableEq V] (x y v : V) :
    project (net ((x,y) ::ₘ D) {v}) = pulse x y 1 v + project (net D {v}) := by
  rw [net_cons,map_add,map_sub]
  simp [pulse,bit]

theorem lower_one [DecidableEq V] (x y v : V) :
    project (net ((y,x) ::ₘ D) {v}) = pulse x y (-1) v + project (net D {v}) := by
  rw [raise_one]
  simp only [pulse]
  split <;> split <;> simp [sub_eq_add_neg,add_comm]

theorem label [DecidableEq V] (f : forget D = pack F.underlying I) :
    ∃ p : E → ZMod 3, (∀ i ∈ I, p i ≠ 0) ∧ ∀ v,
      (∑ i ∈ I, pulse (F.tail i) (F.head i) (p i) v) = project (net D {v}) := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    have u := congrArg Multiset.card f
    have e : D = 0 := Multiset.card_eq_zero.mp (by simpa [pack,forget] using u)
    exact ⟨0,by simp,by simp [e]⟩
  | @insert i I n ih =>
    rw [pack,insert_val_of_notMem n,Multiset.map_cons] at f
    obtain ⟨H,g,w⟩ := peel (x := F.tail i) (y := F.head i) f
    obtain ⟨p,a,b⟩ := ih g
    obtain ⟨z,h,t⟩ : ∃ z : ZMod 3, z ≠ 0 ∧ ∀ v,
        project (net D {v}) = pulse (F.tail i) (F.head i) z v + project (net H {v}) := by
      rcases w with rfl|rfl
      · exact ⟨1,one_ne_zero,raise_one _ _⟩
      exact ⟨-1,neg_ne_zero.mpr one_ne_zero,lower_one _ _⟩
    refine ⟨Function.update p i z,?_,fun v => ?_⟩
    · intro j m
      rcases mem_insert.mp m with rfl|k
      · simpa using h
      rw [Function.update_of_ne (ne_of_mem_of_not_mem k n)]
      exact a j k
    rw [sum_insert n,Function.update_self,t,← b]
    exact congrArg (_ + ·) (sum_congr rfl fun j m => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)])

end ModThree

end
end Xu
