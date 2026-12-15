import XuGraph.Chapter06.ThreeBoundary
import XuGraph.Chapter06.FlowQuestions
import XuGraph.Chapter04.IndexedCuts
import XuGraph.Chapter04.StrongOrientation

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}

def Claim (k : ℕ) := ∀ {V E : Type} [Fintype V] [Fintype E] (G : UGraph V E),
  G.Simple → G.KEdgeConnected k → G.HasNZFlow 3

def Realized [Fintype E] [DecidableEq V] (D : DGraph V E) :=
  ∃ p : E → ZMod 3, bd D p = 0 ∧ ∀ i, p i ≠ 0

def Full (k : ℕ) := ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E),
  D.underlying.KEdgeConnected k → Realized D

theorem four_statement : Claim 4 ↔
    ∀ {V E : Type} [Fintype V] [Fintype E] (G : UGraph V E), G.ThreeFlowQuestion :=
  Iff.rfl

theorem Claim.up (c : Claim 4) : Claim 5 :=
  fun G s h => c G s (le_trans (by decide : 4 ≤ 5) h)

theorem Full.simple (c : Full k) : Claim k := by
  intro V E _ _ G _ h
  classical
  let D := G.orient fun _ => false
  have a : D.underlying = G := G.orient_valid _
  obtain ⟨p,u,w⟩ := c D (a.symm ▸ h)
  exact ⟨D,a,DGraph.three_cast u w⟩

theorem of_flow [Fintype V] [Fintype E] [DecidableEq V] (a : D.underlying.HasNZFlow 3) :
    Realized D := by
  have z : D.underlying.IsOrientation D := rfl
  obtain ⟨f,h,n⟩ := z.nzmod_iff.mp ((UGraph.nz_iff_mod (by decide : 0 < 3)).mp a)
  refine ⟨(fun e => f e),funext (fun v => ?_),fun i b => n i ?_⟩
  · have q := h v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,DGraph.netFlux_sums] at q
    simpa [bd,pulse,sum_sub_distrib] using q
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp b

theorem across [Fintype E] [DecidableEq V] (D : DGraph V E) (A : Finset V) :
    D.acrossCount A = ∑ i, if D.tail i ∈ A ↔ D.head i ∈ A then 0 else 1 := by
  unfold DGraph.acrossCount
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

theorem cut_iff [Fintype V] [Fintype E] [Nontrivial V] [DecidableEq V] :
    D.underlying.KEdgeConnected k ↔
      ∀ A : Finset V, A.Nonempty → A ≠ univ → k ≤ D.acrossCount A := by
  rw [UGraph.k_edge_iff]
  constructor
  · intro h A a t
    rw [← D.across_fin]
    apply h _ a
    by_contra n
    exact t (eq_univ_of_forall fun x => by_contradiction fun m => n ⟨x,m⟩)
  intro h U a b
  classical
  have n : U.toFinset ≠ univ := by
    obtain ⟨y,u⟩ := b
    intro j
    exact u ((Set.mem_toFinset).mp (j.symm ▸ mem_univ y))
  have p := h U.toFinset (Set.toFinset_nonempty.mpr a) n
  rwa [← D.across_fin,Set.coe_toFinset] at p

theorem across_compl [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E) (A : Finset V) :
    D.acrossCount Aᶜ = D.acrossCount A := by
  simp [DGraph.acrossCount,not_iff_not]

theorem transport [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq W]
    (q : V → W) {p : E → ZMod 3} (h : bd D p = 0) (v : W) :
    (∑ i, pulse (q (D.tail i)) (q (D.head i)) (p i) v) = 0 := by
  let U : Set V := {x | q x = v}
  have t : mass (bd D p) U = 0 := by simp [h,mass]
  have j : (∑ i, mass (pulse (D.tail i) (D.head i) (p i)) U) = mass (bd D p) U := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases a : x ∈ U <;> simp [a,bd]
  refine Eq.trans ?_ (j.trans t)
  apply sum_congr rfl
  intro i _
  rw [mass_pulse]
  by_cases a : q (D.tail i) = v <;> by_cases b : q (D.head i) = v <;> simp [U,pulse,a,b]

end Kochol

end
end Xu
