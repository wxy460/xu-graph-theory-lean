import XuGraph.Chapter04.TileCounts
import XuGraph.Chapter04.UncutRectangle

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section

namespace Axis

def start (w k : ℝ) (r : Bool) (x y : ℝ) := if r then w - k*y else k*x

def finish (w k : ℝ) (r : Bool) (x y : ℝ) := if r then w - k*x else k*y

variable {k v : ℝ}

theorem add_width (w : ℝ) (r : Bool) (x s : ℝ) :
    start w k r x (x+s) + k*s = finish w k r x (x+s) := by
  cases r <;> simp [start,finish] <;> ring

theorem length (w : ℝ) (r : Bool) (x y : ℝ) :
    finish w k r x y - start w k r x y = k*(y-x) := by
  cases r <;> simp [start,finish] <;> ring

theorem grows (hk : 0 < k) (w : ℝ) (r : Bool) {x y : ℝ} (h : x < y) :
    start w k r x y < finish w k r x y :=
  sub_pos.mp ((length w r x y).symm ▸ mul_pos hk (sub_pos.mpr h))

theorem inside (hk : 0 < k) (w : ℝ) (r : Bool) {a b x y : ℝ} (l : a ≤ x) (u : y ≤ b) :
    start w k r a b ≤ start w k r x y ∧ finish w k r x y ≤ finish w k r a b := by
  have p := mul_le_mul_of_nonneg_left l hk.le
  have q := mul_le_mul_of_nonneg_left u hk.le
  cases r <;> simp only [start,finish,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith

theorem sample (hk : 0 < k) (w : ℝ) (r : Bool) (U : Finset ℝ) (x : ℝ) :
    ∃ t, ∀ a ∈ U, ∀ b ∈ U, band (start w k r a b) (finish w k r a b) x = band a b t := by
  cases r
  · refine ⟨x/k,fun a _ b _ => ?_⟩
    simp only [start,finish,Bool.false_eq_true,if_false,band,le_div_iff₀ hk,mul_comm _ k]
  obtain ⟨t,_,ht⟩ := immediately_before U ((w-x)/k)
  refine ⟨t,fun a ha b hb => ?_⟩
  have step (z : ℝ) (hz : z ∈ U) : w-k*z ≤ x ↔ ¬ z ≤ t := by
    rw [ht z hz,lt_div_iff₀ hk,not_lt,mul_comm k]
    constructor <;> intro u <;> linarith
  simp only [start,finish,if_true,band,step a ha,step b hb]
  split_ifs <;> norm_num

theorem compose (w y z : ℝ) (r s : Bool) :
    start (v*w) v s (start w k r y z) (finish w k r y z) =
      start (v*w) (v*k) (r ^^ s) y z := by
  cases r <;> cases s <;> simp [start,finish] <;> ring

theorem restore (hk : 0 < k) (w x y : ℝ) (r : Bool) :
    start w k⁻¹ r (start (k*w) k r x y) (finish (k*w) k r x y) = x := by
  cases r <;> simp [start,finish,mul_sub,inv_mul_cancel_left₀ hk.ne']

end Axis

namespace Squared
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : Squared I} {S : Squared J} {T : Squared K}
    {k v : ℝ} {lr ud f g : Bool} {e : I ≃ J} {d : J ≃ K}

structure Aligned (R : Squared I) (S : Squared J) (k : ℝ) (lr ud : Bool) (e : I ≃ J) : Prop where
  pos : 0 < k
  wide : S.width = k*R.width
  tall : S.height = k*R.height
  side : ∀ i, (S.tile (e i)).side = k*(R.tile i).side
  left : ∀ i, (S.tile (e i)).left =
    Axis.start S.width k lr (R.tile i).left (R.tile i).right
  top : ∀ i, (S.tile (e i)).top =
    Axis.start S.height k ud (R.tile i).top (R.tile i).bottom

theorem aligned_iff : R.Similar S ↔
    ∃ k lr ud e, R.Aligned S k lr ud e ∨ R.swap.Aligned S k lr ud e := by
  constructor
  · rintro ⟨v,s,x,y,t,p,a,b,w⟩
    refine ⟨v,x,y,t,?_⟩
    cases s
    · exact Or.inl ⟨p,a,b,fun i => (w i).1,fun i => (w i).2.1,fun i => (w i).2.2⟩
    exact Or.inr ⟨p,a,b,fun i => (w i).1,fun i => (w i).2.1,fun i => (w i).2.2⟩
  rintro ⟨v,x,y,t,h|h⟩
  · exact ⟨v,false,x,y,t,h.pos,h.wide,h.tall,fun i => ⟨h.side i,h.left i,h.top i⟩⟩
  exact ⟨v,true,x,y,t,h.pos,h.wide,h.tall,fun i => ⟨h.side i,h.left i,h.top i⟩⟩

namespace Aligned

theorem right (h : R.Aligned S k lr ud e) (i : I) :
    (S.tile (e i)).right = Axis.finish S.width k lr (R.tile i).left (R.tile i).right := by
  rw [Tile.right,h.left,h.side,Tile.right,Axis.add_width]

theorem bottom (h : R.Aligned S k lr ud e) (i : I) :
    (S.tile (e i)).bottom = Axis.finish S.height k ud (R.tile i).top (R.tile i).bottom := by
  rw [Tile.bottom,h.top,h.side,Tile.bottom,Axis.add_width]

theorem swap (h : R.Aligned S k lr ud e) : R.swap.Aligned S.swap k ud lr e :=
  ⟨h.pos,h.tall,h.wide,h.side,h.top,h.left⟩

theorem symm (h : R.Aligned S k lr ud e) : S.Aligned R k⁻¹ lr ud e.symm := by
  refine ⟨inv_pos.mpr h.pos,?_,?_,?_,?_,?_⟩
  · rw [h.wide,inv_mul_cancel_left₀ h.pos.ne']
  · rw [h.tall,inv_mul_cancel_left₀ h.pos.ne']
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply,h.side,inv_mul_cancel_left₀ h.pos.ne']
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply,h.left,h.right,h.wide,Axis.restore h.pos]
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Equiv.symm_apply_apply,h.top,h.bottom,h.tall,Axis.restore h.pos]

theorem trans (h : R.Aligned S k lr ud e) (t : S.Aligned T v f g d) :
    R.Aligned T (v*k) (lr ^^ f) (ud ^^ g) (e.trans d) := by
  refine ⟨mul_pos t.pos h.pos,?_,?_,?_,?_,?_⟩
  · rw [t.wide,h.wide,mul_assoc]
  · rw [t.tall,h.tall,mul_assoc]
  · intro i
    rw [Equiv.trans_apply,t.side,h.side,mul_assoc]
  · intro i
    rw [Equiv.trans_apply,t.left,h.left,h.right,t.wide,Axis.compose]
  intro i
  rw [Equiv.trans_apply,t.top,h.top,h.bottom,t.tall,Axis.compose]

end Aligned

theorem Similar.refl (R : Squared I) : R.Similar R := by
  refine ⟨1,false,false,false,Equiv.refl _,by norm_num,?_,?_,?_⟩ <;> simp

theorem Similar.symm (h : R.Similar S) : S.Similar R := by
  obtain ⟨k,lr,ud,e,r|r⟩ := aligned_iff.mp h
  · exact aligned_iff.mpr ⟨_,_,_,_,Or.inl r.symm⟩
  exact aligned_iff.mpr ⟨_,_,_,_,Or.inr r.symm.swap⟩

theorem Similar.trans (h : R.Similar S) (q : S.Similar T) : R.Similar T := by
  obtain ⟨k,lr,ud,e,r|r⟩ := aligned_iff.mp h <;>
    obtain ⟨v,f,g,d,t|t⟩ := aligned_iff.mp q
  · exact aligned_iff.mpr ⟨_,_,_,_,Or.inl (r.trans t)⟩
  · exact aligned_iff.mpr ⟨_,_,_,_,Or.inr (r.swap.trans t)⟩
  · exact aligned_iff.mpr ⟨_,_,_,_,Or.inr (r.trans t)⟩
  exact aligned_iff.mpr ⟨_,_,_,_,Or.inl (r.swap.trans t)⟩

end Squared
end
end Xu.Tiling
