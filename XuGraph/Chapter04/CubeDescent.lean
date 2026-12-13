import XuGraph.Chapter04.CubeLayers

namespace Xu.Dissection
open Xu.Tiling Set
noncomputable section

def approach (x a b t : ℝ) := x+t*((a+b)/2-x)

theorem approach_inside {x a b t : ℝ} (p : a < b) (q : a ≤ x) (r : x ≤ b)
    (l : 0 < t) (u : t < 1) : a < approach x a b t ∧ approach x a b t < b := by
  unfold approach
  have m := mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr q)
  have n := mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr r)
  have h := mul_pos l (sub_pos.mpr p)
  constructor <;> linarith

variable {E : Type*} [Finite E] {t : E → Tile} {z : E → ℝ} {w : ℝ}
    {i : E} {S : Set E} {p : Tile}

theorem Stack.above (h : Stack t z w) (f : Floor t S p) (a : Lightest t S i)
    (k : ∀ j ∈ S, z j = z i) (x y : ℝ) (r : foot (t i) x y) :
    ∃ j, z j = z i+(t i).side ∧
      (t j).Fits (t i).left (t i).right (t i).top (t i).bottom ∧ foot (t j) x y := by
  let b := z i+(t i).side
  let u := approach x (t i).left (t i).right
  let v := approach y (t i).top (t i).bottom
  have bs : b < w := h.space f a k
  obtain ⟨⟨ip,l,d,g,m⟩,n,_⟩ := h.fits i
  have b0 : 0 ≤ b := add_nonneg n ip.le
  have deep' (q : ℝ) (o : 0 < q) (q1 : q < 1) : deep (t i) (u q) (v q) := by
    obtain ⟨x1,x2⟩ := approach_inside (lt_add_of_pos_right _ ip) r.1 r.2.1 o q1
    obtain ⟨y1,y2⟩ := approach_inside (lt_add_of_pos_right _ ip) r.2.2.1 r.2.2.2 o q1
    exact ⟨x1,x2,y1,y2⟩
  let C (j : E) := {q | foot (t j) (u q) (v q) ∧ z j ≤ b+q ∧ b+q ≤ z j+(t j).side}
  have hc (j : E) : IsClosed (C j) := by
    simp only [C,setOf_and]
    exact (foot_closed _ (by unfold u approach;fun_prop) (by unfold v approach;fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const))
  obtain ⟨j,j0,q,jq,o,s⟩ := on_ray hc (lt_min zero_lt_one (sub_pos.mpr bs)) (by
    intro q o s
    obtain ⟨e,e'⟩ := lt_min_iff.mp s
    obtain ⟨x1,x2,y1,y2⟩ := deep' q o e
    exact h.cover (u q) (v q) (b+q) (l.trans x1.le) (x2.le.trans d)
      (g.trans y1.le) (y2.le.trans m) (add_nonneg b0 o.le) (by linarith))
  simp only [C,mem_setOf_eq,u,v,approach,zero_mul,add_zero] at j0
  have y' := deep' q o (lt_min_iff.mp s).1
  have e := h.next_base y' jq.1 j0.2.1 ((lt_add_of_pos_right b o).trans_le jq.2.2)
  exact ⟨j,e,confined (f.gaps a) y' jq.1 (h.fits j).1.1 (h.room f a k e),j0.1⟩

theorem Stack.next (h : Stack t z w) (f : Floor t S p) (a : Lightest t S i)
    (k : ∀ j ∈ S, z j = z i) :
    ∃ T, Floor t T (t i) ∧ ∀ j ∈ T, z j = z i+(t i).side := by
  let T := {j | z j = z i+(t i).side ∧
    (t j).Fits (t i).left (t i).right (t i).top (t i).bottom}
  have o := (h.fits i).1.1
  have g : ∀ j ∈ T, z j = z i+(t i).side := fun _ m => m.1
  refine ⟨T,h.same (fun j (m : j ∈ T) => m.2) ?_ o ?_ g,g⟩
  · intro j m
    obtain ⟨_,s,r,_⟩ := m.2
    have ne : j ≠ i := by
      intro e
      have q := g j m
      rw [e] at q
      linarith
    exact lt_of_le_of_ne (by unfold Tile.right at r; linarith) (fun n => ne (h.unique n))
  intro x y v
  obtain ⟨j,b,c,d⟩ := h.above f a k x y v
  exact ⟨j,⟨b,c⟩,d⟩

theorem Stack.light (h : Stack t z w) (f : Floor t S p) : ∃ i, Lightest t S i := by
  classical
  obtain ⟨j,m,_⟩ := f.cover p.left p.top
    ⟨le_rfl,(lt_add_of_pos_right _ f.pos).le,le_rfl,(lt_add_of_pos_right _ f.pos).le⟩
  obtain ⟨i,d,k⟩ := (Set.toFinite S).exists_minimalFor (fun i => (t i).side) S ⟨j,m⟩
  refine ⟨i,d,fun j n e => ?_⟩
  exact lt_of_not_ge fun r => e (h.unique (le_antisymm r (k n r)))

theorem Stack.impossible (h : Stack t z w) : False := by
  classical
  let B := {i | ∃ S, ∃ p, Floor t S p ∧ Lightest t S i ∧ ∀ j ∈ S, z j = z i}
  have u : B.Nonempty := by
    obtain ⟨i,m⟩ := h.light h.first
    have a : z i = 0 := m.mem
    exact ⟨i,_,_,h.first,m,fun j b => Eq.trans b a.symm⟩
  obtain ⟨i,⟨S,p,f,m,g⟩,k⟩ := (Set.toFinite B).exists_minimalFor (fun i => (t i).side) B u
  obtain ⟨T,d,v⟩ := h.next f m g
  obtain ⟨j,c⟩ := h.light d
  have e := d.small j c.mem
  have b : j ∈ B := ⟨T,_,d,c,fun l q => (v l q).trans (v j c.mem).symm⟩
  exact e.not_ge (k b e.le)

end
end Xu.Dissection
