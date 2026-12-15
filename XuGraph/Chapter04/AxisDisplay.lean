import XuGraph.Chapter04.AxisAddress

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section
namespace Template
variable {n : ℕ} {R S : Squared (Fin n)} {p : Template n} {k : ℝ}
  {lr ud : Bool} {e : Fin n ≃ Fin n}

structure Displays (p : Template n) (R : Squared (Fin n)) (k : ℝ) (lr ud : Bool)
    (e : Fin n ≃ Fin n) : Prop where
  pos : 0 < k
  wide : (p.width : ℝ) = k*R.width
  tall : (p.height : ℝ) = k*R.height
  side : ∀ i, (p.piece (e i)).tile.side = k*(R.tile i).side
  left : ∀ i, (p.piece (e i)).tile.left =
    Axis.start p.width k lr (R.tile i).left (R.tile i).right
  top : ∀ i, (p.piece (e i)).tile.top =
    Axis.start p.height k ud (R.tile i).top (R.tile i).bottom

namespace Displays

theorem right (h : p.Displays R k lr ud e) (i : Fin n) :
    (p.piece (e i)).tile.right = Axis.finish p.width k lr (R.tile i).left (R.tile i).right := by
  rw [Tile.right,h.left,h.side,Tile.right,Axis.add_width]

theorem bottom (h : p.Displays R k lr ud e) (i : Fin n) :
    (p.piece (e i)).tile.bottom = Axis.finish p.height k ud (R.tile i).top (R.tile i).bottom := by
  rw [Tile.bottom,h.top,h.side,Tile.bottom,Axis.add_width]

theorem tiles (h : p.Displays R k lr ud e) :
    Tiles (fun i => (p.piece i).tile) univ 0 p.width 0 p.height := by
  have a : Axis.start p.width k lr 0 R.width = 0 := by cases lr <;> simp [Axis.start,h.wide]
  have b : Axis.start p.height k ud 0 R.height = 0 := by cases ud <;> simp [Axis.start,h.tall]
  have c : Axis.finish p.width k lr 0 R.width = p.width := by cases lr <;> simp [Axis.finish,h.wide]
  have d : Axis.finish p.height k ud 0 R.height = p.height := by cases ud <;> simp [Axis.finish,h.tall]
  refine ⟨h.wide ▸ mul_pos h.pos R.tiling.wide,h.tall ▸ mul_pos h.pos R.tiling.tall,?_,?_⟩
  · intro j _
    obtain ⟨i,rfl⟩ := e.surjective j
    obtain ⟨w,x,y,u,v⟩ := R.tiling.fits i (mem_univ _)
    simp only [Tile.Fits,h.left,h.right,h.top,h.bottom,h.side]
    have t := Axis.inside h.pos p.width lr x y
    have r := Axis.inside h.pos p.height ud u v
    rw [a,c] at t
    rw [b,d] at r
    exact ⟨mul_pos h.pos w,t.1,t.2,r⟩
  intro x y
  obtain ⟨s,h₁,k₁⟩ := Axis.sample_all h.pos p.width lr univ
    (fun i => (R.tile i).left) (fun i => (R.tile i).right) 0 R.width x
  obtain ⟨t,h₂,k₂⟩ := Axis.sample_all h.pos p.height ud univ
    (fun i => (R.tile i).top) (fun i => (R.tile i).bottom) 0 R.height y
  rw [a,c] at h₁
  rw [b,d] at h₂
  rw [h₁,h₂,← R.tiling.cover s t,← Equiv.sum_comp e]
  refine sum_congr rfl fun i hi => ?_
  simp only [Tile.X,Tile.Y,h.left,h.right,h.top,h.bottom]
  exact congrArg₂ (· * ·) (k₁ i hi) (k₂ i hi)

def asFigure (h : p.Displays R k lr ud e) : Squared (Fin n) :=
  ⟨p.width,p.height,fun j => (p.piece j).tile,R.count,h.tiles⟩

theorem matched (h : p.Displays R k lr ud e) :
    R.Similar h.asFigure :=
  Squared.aligned_iff.mpr ⟨k,lr,ud,e,.inl ⟨h.pos,h.wide,h.tall,h.side,h.left,h.top⟩⟩

end Displays
def Named (p : Template n) (R : Squared (Fin n)) :=
  ∃ k lr ud e, p.Displays R k lr ud e

theorem Named.similar (h : p.Named R) (g : p.Named S) : R.Similar S := by
  obtain ⟨k,lr,ud,e,t⟩ := h
  obtain ⟨v,r,s,f,u⟩ := g
  exact t.matched.trans u.matched.symm

end Template
end
end Xu.Tiling
