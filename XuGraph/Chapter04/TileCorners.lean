import XuGraph.Chapter04.SquaredRectangle

namespace Xu.Tiling
noncomputable section
open Finset
variable {E : Type*} {t : E → Tile} {S : Finset E} {l r a b : ℝ}

theorem jump_ends {u v z : ℝ} (h : jump u v z ≠ 0) : u = z ∨ v = z := by
  by_contra! k
  exact h (by simp [jump,k])

theorem Tiles.corner_tile (h : Tiles t S l r a b) (x y : Bool) :
    ∃ i ∈ S, (if x then (t i).right = r else (t i).left = l) ∧
      (if y then (t i).bottom = b else (t i).top = a) := by
  let u := if x then r else l
  let v := if y then b else a
  have nz : ∑ i ∈ S, jump (t i).left (t i).right u * jump (t i).top (t i).bottom v ≠ 0 := by
    rw [h.cover.corners]
    cases x <;> cases y <;> simp [jump,u,v,h.wide.ne,h.wide.ne',h.tall.ne,h.tall.ne']
  obtain ⟨i,mi,k⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨p,j,q,d,e⟩ := h.fits i mi
  obtain ⟨s,m⟩ := mul_ne_zero_iff.mp k
  have h₁ := jump_ends s
  have h₂ := jump_ends m
  have f : (t i).left < (t i).right := lt_add_of_pos_right _ p
  have g : (t i).top < (t i).bottom := lt_add_of_pos_right _ p
  refine ⟨i,mi,?_,?_⟩
  · cases x
    · exact h₁.resolve_right ((j.trans_lt f).ne')
    exact h₁.resolve_left ((f.trans_le q).ne)
  cases y
  · exact h₂.resolve_right ((d.trans_lt g).ne')
  exact h₂.resolve_left ((g.trans_le e).ne)

theorem Tiles.whole_tile (h : Tiles t S l r a b) {i : E} (m : i ∈ S)
    (c : (t i).left = l) (d : (t i).right = r) (e : (t i).top = a) (f : (t i).bottom = b) :
    S.card = 1 := by
  classical
  apply card_eq_one.mpr
  refine ⟨i,ext fun j => ?_⟩
  rw [mem_singleton]
  refine ⟨fun n => ?_,fun u => u.symm ▸ m⟩
  obtain ⟨p,q,g,k,z⟩ := h.fits j n
  apply h.disjoint n m ((t j).inside_corner p)
  rw [Tile.Inside,c,d,e,f]
  exact ⟨q,(lt_add_of_pos_right _ p).trans_le g,k,(lt_add_of_pos_right _ p).trans_le z⟩

theorem Tiles.all_of_same {T : Finset E}
    (h : Tiles t S l r a b) (k : Tiles t T l r a b) (s : T ⊆ S) : S ⊆ T := by
  intro i m
  obtain ⟨p,q,g,u,v⟩ := h.fits i m
  obtain ⟨j,⟨mj,d⟩,_⟩ := k.unique q ((lt_add_of_pos_right _ p).trans_le g) u
    ((lt_add_of_pos_right _ p).trans_le v)
  rwa [h.disjoint m (s mj) ((t i).inside_corner p) d]

def NoInnerCorners (t : E → Tile) (W H : ℝ) :=
  ∀ i j, i ≠ j → (t i).right ≤ (t j).right → (t i).bottom ≤ (t j).bottom →
    (t i).left ≤ (t j).left → (t i).top ≤ (t j).top →
    (∃ u, (t u).left = (t i).left ∧ (t u).bottom = (t j).bottom) →
    (∃ v, (t v).right = (t j).right ∧ (t v).top = (t i).top) →
    (t i).left = 0 ∧ (t i).top = 0 ∧ (t j).right = W ∧ (t j).bottom = H

theorem Squared.simple_of_corners [Fintype E] (R : Squared E)
    (test : NoInnerCorners R.tile R.width R.height) : R.Simple := by
  rintro ⟨T,p,k,l,r,a,b,v⟩
  obtain ⟨i,mi,c,d⟩ := v.corner_tile false false
  obtain ⟨j,mj,e,f⟩ := v.corner_tile true true
  obtain ⟨u,_,u₁,u₂⟩ := v.corner_tile false true
  obtain ⟨w,_,w₁,w₂⟩ := v.corner_tile true false
  simp only [Bool.false_eq_true,if_false,if_true] at c d e f u₁ u₂ w₁ w₂
  have ne : i ≠ j := by
    rintro rfl
    have z := v.whole_tile mi c e d f
    omega
  obtain ⟨_,_,i₁,_,i₂⟩ := v.fits i mi
  obtain ⟨_,j₁,_,j₂,_⟩ := v.fits j mj
  have t := test i j ne (by rwa [e]) (by rwa [f]) (by rwa [c]) (by rwa [d])
    ⟨u,u₁.trans c.symm,u₂.trans f.symm⟩ ⟨w,w₁.trans e.symm,w₂.trans d.symm⟩
  rw [c,d,e,f] at t
  obtain ⟨rfl,rfl,rfl,rfl⟩ := t
  exact p.2 (R.tiling.all_of_same v p.1)

end
end Xu.Tiling
