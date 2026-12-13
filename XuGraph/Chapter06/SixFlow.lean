import XuGraph.Chapter06.FlowInduction
import XuGraph.Chapter02.CutDeletion
import XuGraph.Chapter06.FlowArithmetic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

variable [Fintype V] [Fintype E]

namespace DGraph.Six

theorem single_bridge {S : Set V} (h : Single D univ S e) : D.underlying.Bridge e := by
  classical
  let G := D.underlying
  have t : G.IsCut {e} := by
    refine ⟨⟨S,fun i => ?_⟩,singleton_nonempty _⟩
    rw [mem_singleton,G.sides (x := D.tail i) (y := D.head i) rfl]
    exact ⟨by rintro rfl; exact h.2.1,h.2.2 _ (mem_univ _)⟩
  have r : (G.cograph {e}).related = (G.deletedEdge e).related := by
    have m : (G.cograph {e}).Adj = (G.deletedEdge e).Adj := by
      ext x y
      constructor
      · rintro ⟨i,k⟩
        exact ⟨⟨i.val,fun a => mem_compl.mp i.property (mem_singleton.mpr a)⟩,k⟩
      rintro ⟨i,k⟩
      exact ⟨⟨i.val,mem_compl.mpr (fun a => i.property (mem_singleton.mp a))⟩,k⟩
    apply Setoid.ext
    intro x y
    change Relation.ReflTransGen _ _ _ ↔ Relation.ReflTransGen _ _ _
    rw [m]
  have a := G.deletion_increases t
  unfold UGraph.components at a
  rw [r] at a
  exact a

theorem pair [DecidableEq V] (h : ∀ i, ¬D.underlying.Bridge i) :
    ∃ f : E → ZMod 2, ∃ g : E → ZMod 3,
      bd D f = 0 ∧ bd D g = 0 ∧ ∀ i, f i ≠ 0 ∨ g i ≠ 0 := by
  have r : Request D univ ∅ 0 :=
    ⟨fun _ m => (m rfl).elim,fun _ _ => by simp [mass],fun _ i s => (h i (single_bridge s)).elim⟩
  obtain ⟨f,g,a⟩ := solve r
  refine ⟨f,g,a.prescribed,?_,fun i => a.cover _ (mem_univ _)⟩
  ext x
  by_contra k
  exact ((a.terminals _).mp k).1

theorem cast [DecidableEq V] [NeZero k] (p : E → ZMod k) (h : bd D p = 0) :
    ∃ f, D.KFlow k f ∧ ∀ i, (f i : ZMod k) = p i := by
  let q i : ℤ := (p i).val
  have z : D.ModFlow k q := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,netFlux_sums]
    have l := congrFun h v
    simpa [q,bd,pulse,sum_sub_distrib] using l
  obtain ⟨f,w,m⟩ := z.lift (Nat.pos_of_ne_zero (NeZero.ne k))
  refine ⟨f,w,fun i => ?_⟩
  rw [← (ZMod.intCast_eq_intCast_iff _ _ _).mpr (m i)]
  simp [q]

theorem exists_six (h : ∀ i, ¬D.underlying.Bridge i) : ∃ f, D.NZFlow 6 f := by
  classical
  obtain ⟨a,b,c,d,e⟩ := pair h
  obtain ⟨f,u,w⟩ := cast a c
  obtain ⟨g,v,z⟩ := cast b d
  refine ⟨_,u.combine_nz v (by decide) (fun i => ?_)⟩
  have m := e i
  rw [← w,← z] at m
  exact m.imp (fun k r => k (by simp [r])) (fun k r => k (by simp [r]))

end DGraph.Six

namespace UGraph

theorem six_flow (h : ∀ i, ¬G.Bridge i) : G.HasNZFlow 6 := by
  have q := G.orient_valid (fun _ => false)
  exact ⟨_,q,DGraph.Six.exists_six (by rw [show (G.orient _).underlying = G from q]; exact h)⟩

theorem eight_flow (h : ∀ i, ¬G.Bridge i) : G.HasNZFlow 8 := (six_flow h).mono (by decide)

theorem flow_iff_no_bridge (k : ℕ) (n : 6 ≤ k) : G.HasNZFlow k ↔ ∀ i, ¬G.Bridge i :=
  ⟨fun a => a.no_bridge,fun h => (six_flow h).mono n⟩

end UGraph

end
end Xu
