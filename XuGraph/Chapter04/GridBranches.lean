import XuGraph.Chapter04.TileGrid
import XuGraph.Chapter03.MinorModels
import XuGraph.Chapter03.PlanarSimplePart

namespace Xu.Tiling.Squared
open LineGrid
noncomputable section
open scoped Classical
variable {E : Type*} [Fintype E] (R : Squared E)

def leg (p : Port E) : Node R.ticks := (⟨_,R.tick_m p.1⟩,⟨_,R.tick_y p⟩)

theorem leg_bar (p) : R.InBar p (R.leg p) := ⟨rfl,R.marker_bounds _⟩

theorem leg_mem (p) : R.leg p ∈ R.branch (R.lineOf p) := .inl ⟨p,rfl,R.leg_bar p⟩

theorem overlap_implies {e f : Option E} (h : R.border e ≤ R.endX f) :
    R.startX e ≤ R.endX f := by
  cases e
  · exact (R.end_bounds f).1.trans (R.x_pos f).le
  exact h

theorem bar_stem {p : Port E} {e : Option E} {a} (b : R.InBar p a)
    (s : R.InStem e a) : False := by
  obtain ⟨i,j,k⟩ := b
  obtain ⟨u,v,w⟩ := s
  rw [i] at v w
  rw [u] at j k
  exact R.marker_avoids e p v w j k

theorem branch_unique {i j : R.Line} {a} (hi : a ∈ R.branch i) (hj : a ∈ R.branch j) :
    i = j := by
  rcases hi with ⟨p,rfl,b⟩|⟨e,rfl,s⟩ <;> rcases hj with ⟨q,rfl,c⟩|⟨f,rfl,t⟩
  · exact R.horizontal.agree p q ⟨b.1.symm.trans c.1,
      R.overlap_implies (b.2.1.trans c.2.2),R.overlap_implies (c.2.1.trans b.2.2)⟩
  · exact (R.bar_stem b t).elim
  · exact (R.bar_stem c s).elim
  rw [R.marker_unique (s.1.symm.trans t.1) s.2.1 s.2.2 t.2.1 t.2.2]

variable {R} {v : R.Line} {P : Node R.ticks → Prop}

theorem along_bar (st : R.mesh.StableOn (R.branch v) P) {p} (h : R.lineOf p = v)
    {a b} (i : R.InBar p a) (j : R.InBar p b) : P a ↔ P b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,z⟩ := b
  have yz : y = z := Subtype.ext (i.1.trans j.1.symm)
  subst z
  apply LineGrid.horizontal st
  intro w t
  refine Or.inl ⟨p,h,i.1,?_⟩
  rcases t with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨i.2.1.trans l,le_trans r j.2.2⟩
  exact ⟨j.2.1.trans l,le_trans r i.2.2⟩

theorem along_line (st : R.mesh.StableOn (R.branch v) P) {p q}
    (r : Relation.EqvGen R.Meets p q) (h : R.lineOf p = v) :
    P (R.leg p) ↔ P (R.leg q) := by
  induction r with
  | rel p q a =>
    have m : max (R.border p.1) (R.border q.1) ∈ R.ticks := by
      rcases max_choice (R.border p.1) (R.border q.1) with k|k <;> rw [k] <;> apply tick_l
    let x : Node R.ticks := (⟨_,m⟩,⟨_,R.tick_y p⟩)
    have b (e : Option E) : R.border e ≤ R.endX e := (R.border_le e).trans (R.x_pos e).le
    have i : R.InBar p x := ⟨rfl,le_max_left _ _,max_le (b _) ((R.border_le _).trans a.2.2)⟩
    have j : R.InBar q x := ⟨a.1,le_max_right _ _,max_le ((R.border_le _).trans a.2.1) (b _)⟩
    have k : R.lineOf q = v := (R.horizontal.agree p q a).symm.trans h
    exact (along_bar st h (R.leg_bar _) i).trans (along_bar st k j (R.leg_bar _))
  | refl => exact Iff.rfl
  | symm p q s ih =>
    have k : R.lineOf p = R.lineOf q := Quotient.sound s
    exact (ih (k.trans h)).symm
  | trans p q _ s _ ih jh =>
    have k : R.lineOf p = R.lineOf q := Quotient.sound s
    exact (ih h).trans (jh (k.symm.trans h))

variable (R)

theorem stalk_mem {e : Option E} {z : ↥R.ticks}
    (l : R.ordinate (e,false) ≤ z.val) (r : z.val < R.ordinate (e,true)) :
    (⟨_,R.tick_m e⟩,z) ∈ R.branch (R.lineOf (e,false)) := by
  rcases l.eq_or_lt with k|k
  · exact Or.inl ⟨(e,false),rfl,k.symm,R.marker_bounds _⟩
  exact Or.inr ⟨e,rfl,rfl,k,r⟩

theorem branch_joined (v : R.Line) : R.mesh.Joined (R.branch v) := by
  intro P st
  obtain ⟨p,rfl⟩ := R.onto_line v
  suffices o : ∀ a ∈ R.branch (R.lineOf p), P (R.leg p) ↔ P a from
    fun a i b j => ((o a i).symm.trans (o b j)).mp
  rintro a (⟨q,k,i⟩|⟨e,k,i⟩)
  · exact (along_line st (Quotient.exact k.symm) rfl).trans (along_bar st k (R.leg_bar _) i)
  refine (along_line st (Quotient.exact k.symm) rfl).trans ?_
  obtain ⟨x,y⟩ := a
  have u : x = ⟨_,R.tick_m e⟩ := Subtype.ext i.1
  subst x
  apply LineGrid.vertical st i.2.1.le
  intro z l r
  rw [← k]
  exact R.stalk_mem l (lt_of_le_of_lt r i.2.2)

theorem branch_link (e : Option E) :
    R.mesh.AdjSets (R.branch (R.lineOf (e,false))) (R.branch (R.lineOf (e,true))) := by
  have lt : (R.leg (e,false)).2 < (R.leg (e,true)).2 := (R.y_bounds _).2.1
  obtain ⟨z,l,n⟩ := previous lt
  exact ⟨_,R.stalk_mem (e := e) (z := z) l n.1,_,R.leg_mem (e,true),
    adjacent _ (.inr ⟨rfl,n⟩)⟩

theorem branch_model : R.mesh.MinorModel R.horizontal.augmented R.branch := by
  refine ⟨?_,R.branch_joined,R.branch_unique,?_⟩
  · intro i
    obtain ⟨p,rfl⟩ := R.onto_line i
    exact ⟨_,R.leg_mem p⟩
  rintro i j ⟨e,h⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact R.branch_link e
  exact (R.branch_link e).symm

theorem horizontal_planar : R.horizontal.augmented.Planar := by
  apply UGraph.planar_iff_simple_parts.mpr
  intro F K _ s t
  have u : R.mesh.MinorModel K R.branch :=
    { R.branch_model with links := fun h => R.branch_model.links (t.adj h) }
  exact (u.minor s).planar (LineGrid.planar R.tick_exists)

end
end Xu.Tiling.Squared
