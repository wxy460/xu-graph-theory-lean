import XuGraph.Chapter07.ShrikhandeGraph
import XuGraph.Chapter07.CliqueTransitive

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

namespace Rook

open Shrikhande (P)
open Replacement.Double (send sent Dart)

def linked (u v : P) : Bool := decide
  ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2))

def raw : SimpleGraph P where
  Adj u v := linked u v = true
  symm := by
    change ∀ ⦃u v⦄, linked u v = true → linked v u = true
    decide +kernel
  loopless := ⟨by
    change ∀ u, ¬linked u u = true
    decide +kernel⟩

def graph := asGraph raw

theorem link (u v : P) : graph.Adj u v ↔ linked u v = true := asGraph_adj raw u v

theorem criterion (u v : P) : graph.Adj u v ↔
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2) := by
  simp [link,linked]

theorem counts (u : P) : graph.valency u = 6 := by
  have t : ∀ u : P, #{v | linked u v = true} = 6 := by decide +kernel
  rw [← t u,valency]
  congr 1
  ext z
  simp [link]

set_option maxHeartbeats 5000000 in
theorem common (u v : P) (h : u ≠ v) : graph.shared u v = 2 := by
  have t : ∀ a b : P, a ≠ b → #{z | linked a z = true ∧ linked b z = true} = 2 := by
    decide +kernel
  rw [← t u v h,shared]
  congr 1
  ext z
  simp [link]

theorem parameters : graph.StrongParameters 6 2 2 := by
  refine ⟨asGraph_simple raw,counts,fun x y h => common x y ?_,fun x y n _ => common x y n⟩
  rintro rfl
  exact raw.loopless.irrefl x ((link x x).mp h)

theorem numbers : graph.IntersectionNumbers (StrongParameters.backward 2)
    (StrongParameters.level 6 2 2) (StrongParameters.forward 6 2) :=
  parameters.numbers (by decide)

theorem move (a b u v : Fin 4) (h : a = b ↔ u = v) :
    ∃ f : Equiv.Perm (Fin 4), f a = u ∧ f b = v := by
  by_cases n : a = b
  · have e := h.mp n
    subst b v
    exact ⟨Equiv.swap a u,Equiv.swap_apply_left _ _,Equiv.swap_apply_left _ _⟩
  let c : Dart (Fin 4) := ⟨a,b,n⟩
  let d : Dart (Fin 4) := ⟨u,v,mt h.mpr n⟩
  exact ⟨send c d,congrArg Dart.base (sent c d),congrArg Dart.tip (sent c d)⟩

def transpose : relGroup graph.Adj :=
  ⟨Equiv.prodComm _ _,by
    intro x y
    simp only [criterion,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
    tauto⟩

theorem direct (x y u v : P) (a : x.1 = y.1 ↔ u.1 = v.1) (b : x.2 = y.2 ↔ u.2 = v.2) :
    ∃ f : relGroup graph.Adj, f.val x = u ∧ f.val y = v := by
  obtain ⟨r,r₁,r₂⟩ := move _ _ _ _ a
  obtain ⟨c,c₁,c₂⟩ := move _ _ _ _ b
  exact ⟨⟨r.prodCongr c,by
    intro p q
    simp [criterion,r.injective.eq_iff,c.injective.eq_iff]⟩,Prod.ext r₁ c₁,Prod.ext r₂ c₂⟩

theorem transitive : graph.DistanceTransitive := by
  refine ⟨parameters.connected (by decide),?_⟩
  intro x y u v h
  have i : x = y ↔ u = v := by
    exact ⟨fun e => Chain.distance_zero.mp (h.symm.trans (Chain.distance_zero.mpr e)),
      fun e => Chain.distance_zero.mp (h.trans (Chain.distance_zero.mpr e))⟩
  have j : graph.Adj x y ↔ graph.Adj u v := by
    rw [← unit_iff parameters.simple,← unit_iff parameters.simple,h]
  have cases' : ((x.1 = y.1 ↔ u.1 = v.1) ∧ (x.2 = y.2 ↔ u.2 = v.2)) ∨
      ((x.2 = y.2 ↔ u.1 = v.1) ∧ (x.1 = y.1 ↔ u.2 = v.2)) := by
    rw [criterion,criterion] at j
    rw [Prod.ext_iff,Prod.ext_iff] at i
    tauto
  rcases cases' with ⟨a,b⟩|⟨a,b⟩
  · exact direct x y u v a b
  obtain ⟨f,p,q⟩ := direct x.swap y.swap u v a b
  exact ⟨f * transpose,p,q⟩

end Rook

end UGraph

end
end Xu
