import XuGraph.Chapter06.KocholExpand
import XuGraph.Chapter06.KocholExtension

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}

open ModThree.Task

theorem Full.down (c : Full 5) : Full 4 := by
  intro W F _ _ _ D g
  let P : ModThree.Task W := ⟨univ,pack D.underlying univ,0,0,0⟩
  have h : Ready P := by
    refine ⟨fun _ _ _ => ⟨mem_univ _,mem_univ _⟩,by simp [P,off],Or.inl (by simp [P,total]),?_⟩
    intro A i
    change 4 ≤ width (pack D.underlying univ) A + P.total A
    rw [packed_width]
    exact (DGraph.cut_at_least g i).trans (Nat.le_add_right _ _)
  obtain ⟨I,f,w⟩ := solve c h
  obtain ⟨p,n,u⟩ := label (F := D) (I := univ) f
  refine ⟨p,funext fun x => ?_,fun i => n i (mem_univ _)⟩
  change (∑ i, pulse (D.tail i) (D.head i) (p i) x) = 0
  rw [u]
  simpa [P,off] using w x (mem_univ x)

theorem Claim.down (h : Claim 5) : Claim 4 := Full.simple (Full.down (Claim.all_graphs h))

theorem equivalent : Claim 4 ↔ Claim 5 := ⟨Claim.up,Claim.down⟩

theorem textbook :
    (∀ {V E : Type} [Fintype V] [Fintype E] (G : UGraph V E), G.ThreeFlowQuestion) ↔
      (∀ {V E : Type} [Fintype V] [Fintype E] (G : UGraph V E),
        G.Simple → G.KEdgeConnected 5 → G.HasNZFlow 3) :=
  equivalent

theorem multigraph : Full 4 ↔ Full 5 :=
  ⟨by intro c V E _ _ _ D h; exact c D (le_trans (by decide : 4 ≤ 5) h),Full.down⟩

theorem unrestricted [Fintype V] [Fintype E] (c : Claim 5) (h : G.KEdgeConnected 4) : G.HasNZFlow 3 := by
  let D := G.orient fun _ => false
  have d : D.underlying = G := G.orient_valid _
  obtain ⟨p,e,n⟩ := Full.down (Claim.all_graphs c) D (by rw [d];exact h)
  exact ⟨D,d,DGraph.three_cast e n⟩

end Kochol

end
end Xu
