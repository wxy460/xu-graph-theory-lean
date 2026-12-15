import XuGraph.Chapter06.KocholBase

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}
variable {a b c d : V} {C : Finset V}

def headCount (A : Finset V) (a b c d : V) :=
  bit A a + bit A b + bit A c + bit A d

def Works (M : Multiset (Sym2 V)) (S : Finset V) (a b c d : V) :=
  ∀ A ⊆ S, a ∈ A → b ∈ A → c ∉ A → d ∉ A → 4 ≤ width M A

def gapBit (p q : Bool) : ℕ := if p = q then 0 else 1

set_option synthInstance.maxSize 512 in
theorem cube_test : ∀ i j k u v w : Bool,
    gapBit (i && j && k) (u && v && w) +
    gapBit (i && !j && !k) (u && !v && !w) +
    gapBit (!i && j && !k) (!u && v && !w) +
    gapBit (!i && !j && k) (!u && !v && w) ≤
      gapBit i u + gapBit j v + gapBit k w := by decide

theorem cube_bound (M : Multiset (Sym2 V)) (A B C : Finset V) :
    width M (A ∩ B ∩ C) + width M (A \ (B ∪ C)) +
      width M (B \ (A ∪ C)) + width M (C \ (A ∪ B)) ≤
      width M A + width M B + width M C := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      have u := cube_test (decide (x ∈ A)) (decide (x ∈ B)) (decide (x ∈ C))
        (decide (y ∈ A)) (decide (y ∈ B)) (decide (y ∈ C))
      have k (U : Finset V) : crosses U s(x,y) = gapBit (decide (x ∈ U)) (decide (y ∈ U)) := by
        by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> simp [a,b,gapBit]
      have z (U W T : Finset V) (v : V) :
          decide (v ∈ U \ (W ∪ T)) = (decide (v ∈ U) && !decide (v ∈ W) && !decide (v ∈ T)) := by
        simp [not_or,Bool.and_assoc]
      have z' (U W : Finset V) (v : V) :
          decide (v ∈ U ∩ W) = (decide (v ∈ U) && decide (v ∈ W)) := by simp
      simp only [width_cons,k,z,z']
      simp only [Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] at u ⊢
      omega

theorem choose_pair
    (h : ∀ A ⊆ S, headCount A a b c d = 1 → 3 ≤ width M A) :
    Works M S a b c d ∨ Works M S a c b d ∨ Works M S a d b c := by
  by_contra! w
  unfold Works at w
  push Not at w
  obtain ⟨⟨A,r,j,k,l,m,p⟩,⟨B,s,t,u,v,z,q⟩,⟨C,o,i,f,g,e,y⟩⟩ := w
  have bound := cube_bound M A B C
  have a₁ := h (A ∩ B ∩ C) (inter_subset_left.trans (inter_subset_left.trans r)) (by
    simp [headCount,bit, *])
  have a₂ := h (A \ (B ∪ C)) (sdiff_subset.trans r) (by simp [headCount,bit, *])
  have a₃ := h (B \ (A ∪ C)) (sdiff_subset.trans s) (by simp [headCount,bit, *])
  have a₄ := h (C \ (A ∪ B)) (sdiff_subset.trans o) (by simp [headCount,bit, *])
  omega

theorem Works.flip (m : Works M S a b c d) (w : Within M S) (ha : a ∈ S) (hb : b ∈ S) :
    Works M S c d a b := by
  intro A _ i j k l
  rw [← width_compl (A := A) w]
  exact m _ sdiff_subset (mem_sdiff.mpr ⟨ha,k⟩) (mem_sdiff.mpr ⟨hb,l⟩)
    (fun e => (mem_sdiff.mp e).2 i) (fun e => (mem_sdiff.mp e).2 j)

theorem Works.usable (m : Works M S a b c d) (w : Within M S)
    (ha : a ∈ S) (hb : b ∈ S) (s : A ⊆ S)
    (p : 4 ≤ width M A + headCount A a b c d) (q : headCount A a b c d ≤ width M A) :
    4 ≤ width M A + crosses A s(a,b) + crosses A s(c,d) := by
  have i := m A s
  have j := m.flip w ha hb A s
  by_cases a₁ : a ∈ A <;> by_cases a₂ : b ∈ A <;> by_cases a₃ : c ∈ A <;>
    by_cases a₄ : d ∈ A <;> simp [headCount,bit,a₁,a₂,a₃,a₄] at i j p q ⊢ <;> omega

end Kochol

end
end Xu
