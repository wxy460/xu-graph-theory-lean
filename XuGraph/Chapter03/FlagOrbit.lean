import XuGraph.Chapter03.FlagTurns

namespace Xu.UGraph.FlagPair
open Finset Equiv
open scoped Classical
noncomputable section
variable {V E F : Type*} {G : UGraph V E} {D : UGraph F E} {h k : ℕ}
  [Fintype V] [Fintype E] [Fintype F] (w : FlagPair G D h k)
include w

theorem face_power : (w.swap 0 * w.swap 1)^h = 1 := by
  ext x : 1
  refine FlagCount.period (w.swap 0) (w.swap 1) (w.back 0) (w.back 1) (w.moved 0) (w.moved 1) _ _
    (w.around_face x.u) (fun a m => ?_) (fun a m => ?_) x (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (fun P p s t y m => w.face_from P s t (mem_filter.mp m).2.symm p)
  · exact mem_filter.mpr ⟨mem_univ _,(w.zero a).2.1.trans (mem_filter.mp m).2⟩
  exact mem_filter.mpr ⟨mem_univ _,(w.one a).2.trans (mem_filter.mp m).2⟩

theorem vertex_power : (w.swap 1 * w.swap 2)^k = 1 := by
  ext x : 1
  refine FlagCount.period (w.swap 1) (w.swap 2) (w.back 1) (w.back 2) (w.moved 1) (w.moved 2) _ _
    (w.around_vertex x.v) (fun a m => ?_) (fun a m => ?_) x (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (fun P p s t y m => w.vertex_from P s t (mem_filter.mp m).2.symm p)
  · exact mem_filter.mpr ⟨mem_univ _,(w.one a).1.trans (mem_filter.mp m).2⟩
  exact mem_filter.mpr ⟨mem_univ _,(w.last a).2.1.trans (mem_filter.mp m).2⟩

theorem edge_power : (w.swap 2 * w.swap 0)^2 = 1 := by
  ext x : 1
  rw [sq]
  change w.flip 2 (w.flip 0 (w.flip 2 (w.flip 0 x))) = x
  rw [w.commute,w.back 2 _,w.back 0 _]

def system : FlagCount.Trio (Flag G D) h k where
  s := w.swap
  twice := w.back
  face := w.face_power
  corner := w.vertex_power
  edge := w.edge_power

omit w [Fintype V] [Fintype E] [Fintype F] in
theorem top (G : UGraph V E) (e : E) : G.Inc e (G.startAt e) := by simp [Inc,← G.at_pair]

omit [Fintype V] [Fintype F] in
theorem onto_vertex : Function.Surjective (Flag.v (G := G) (D := D)) := by
  intro x
  obtain ⟨e,m⟩ := (w.vertex x).1.nonempty
  exact ⟨⟨x,e,_,(inc_cut_iff w.noLoop).mp m,top D e⟩,rfl⟩

omit [Fintype V] [Fintype F] in
theorem onto_face : Function.Surjective (Flag.u (G := G) (D := D)) := by
  intro u
  obtain ⟨a,l⟩ := w.rev.onto_vertex u
  exact ⟨a.rev,l⟩

omit [Fintype V] [Fintype F] in
theorem inhabited : Nonempty (Flag G D) := by
  obtain ⟨a,_⟩ := w.onto_vertex G.vertices.some
  exact ⟨a⟩

theorem all (a : Flag G D) : w.system.From a := by
  intro P p s y
  let Q := fun v => ∀ b : Flag G D, b.v = v → P b
  have z : Q a.v := fun _ m => w.vertex_from P (s 1) (s 2) m.symm p
  have m (v : V) : Q v := by
    induction w.connected a.v v with
    | refl => exact z
    | @tail x t _ e ih =>
      obtain ⟨i,r⟩ := e
      let b : Flag G D := ⟨x,i,_,by simp [Inc,r],top D i⟩
      let c : Flag G D := ⟨t,i,_,by simp [Inc,r],top D i⟩
      have l : P c := w.hold 0 (s 0) (a := b) ⟨rfl,rfl⟩ (ih b rfl)
      exact fun _ j => w.vertex_from P (s 1) (s 2) j.symm l
  exact m _ _ rfl

end
end Xu.UGraph.FlagPair
