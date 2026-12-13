import XuGraph.Chapter06.GTStar

namespace Xu.UGraph
universe u v
open scoped Classical
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : UGraph V E}

def TriangleFreeBelow (n : ℕ) :=
  ∀ {W : Type u} {F : Type v} (H : UGraph W F) [Fintype W] [Fintype F],
    H.order < n → H.NoTriangle → H.Planar → H.Colorable 3

theorem Representation.SquareOn.merge {R : G.PlaneGraph} {U : R.Face} {a b c d : V}
    (q : R.SquareOn U a b c d) (p : R.Accessible) (t : G.NoTriangle)
    (r : ¬ G.threeSteps a c) (ih : TriangleFreeBelow.{u,v} G.order) : G.Colorable 3 := by
  obtain ⟨T,_⟩ := p.spoke q.ac ⟨U,q.ta,q.tc⟩
  have k : (G.addEdge a c).Planar := ⟨T⟩
  apply diagonal_pull q.ac
  apply ih
  · exact Fintype.card_subtype_lt (p := (· ≠ c)) (x := c) (fun h => h rfl)
  · exact t.diagonal q.ac (t b a c (G.adj_symm q.ab) q.bc) r
  exact k.contract q.ac (e := none) rfl

theorem Critical.triangle_free_step {k : ℕ} (h : G.Critical k) (l : 4 ≤ k)
    (t : G.NoTriangle) (p : G.Planar) (ih : TriangleFreeBelow.{u,v} G.order) :
    G.Colorable 3 := by
  obtain ⟨R,g⟩ := p.some.prepare
  obtain ⟨U,a,b,c,d,q⟩ := R.square h.simple t (h.four_bound l)
  exact (q.free g t).elim (fun r => q.merge g t r ih) (fun r => q.next.merge g t r ih)

theorem triangle_free_below (n : ℕ) : TriangleFreeBelow.{u,v} n := by
  induction n with
  | zero => intro _ _ _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E G _ _ a t p
    by_contra h
    have l : 4 ≤ G.chi := Nat.lt_of_not_ge fun e => h (t.loopless.chi_le.mp e)
    obtain ⟨H,q⟩ := t.loopless.chi_spec.critical (by omega)
    have r : (G.restrict H).order ≤ G.order := Fintype.card_subtype_le _
    have k := q.triangle_free_step l
      (t.pull Subtype.val (fun x y => G.restrict_adj H x y))
      (p.restrict H) (fun W _ _ b => ih W (by omega))
    exact h (t.loopless.chi_le.mp (q.value.2 k))

theorem grotzsch (t : G.NoTriangle) (p : G.Planar) : G.Colorable 3 :=
  triangle_free_below (G.order+1) G (Nat.lt_succ_self _) t p

theorem grotzsch_chi (t : G.NoTriangle) (p : G.Planar) : G.chi ≤ 3 :=
  t.loopless.chi_le.mpr (grotzsch t p)

end Xu.UGraph
