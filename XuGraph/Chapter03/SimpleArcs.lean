import XuGraph.Chapter03.Surfaces
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

namespace Xu
open Set Metric unitInterval Topology

def ArcJoin (S : Set ℂ) (x y : ℂ) :=
  x = y ∨ ∃ p : Path x y, Function.Injective p ∧ range p ⊆ S

namespace ArcJoin
variable {S T : Set ℂ} {x y z : ℂ}

theorem take (a : ArcJoin S x y) (n : x ≠ y) :
    ∃ p : Path x y, Function.Injective p ∧ range p ⊆ S :=
  a.resolve_left n

theorem mono (a : ArcJoin S x y) (h : S ⊆ T) : ArcJoin T x y := by
  rcases a with e|⟨p,i,m⟩
  · exact .inl e
  exact .inr ⟨p,i,m.trans h⟩

theorem symm (a : ArcJoin S x y) : ArcJoin S y x := by
  rcases a with e|⟨p,i,m⟩
  · exact .inl e.symm
  refine .inr ⟨p.symm,?_,by rwa [Path.symm_range]⟩
  intro u v h
  have t : unitInterval.symm u = unitInterval.symm v := i h
  simpa using congrArg unitInterval.symm t

theorem subpath_inj {p : Path x y} (i : Function.Injective p) {a b : I} (n : a ≠ b) :
    Function.Injective (p.subpath a b) := by
  intro u v h
  have e : Icc.convexCombo a b u = Icc.convexCombo a b v := i h
  have k := congrArg Subtype.val e
  rw [Icc.coe_convexCombo,Icc.coe_convexCombo] at k
  apply Subtype.ext
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (a : ℝ) ≠ b from fun eq => n (Subtype.ext eq)))
  linarith

theorem subpath {p : Path x y} (i : Function.Injective p) {a b : I} (h : a ≤ b)
    (t : p '' Icc a b ⊆ S) : ArcJoin S (p a) (p b) := by
  by_cases e : a = b
  · exact .inl (congrArg p e)
  exact .inr ⟨p.subpath a b,subpath_inj i e,by rwa [Path.range_subpath_of_le p a b h]⟩

theorem concat_inj {p : Path x y} {q : Path y z} (i : Function.Injective p)
    (j : Function.Injective q) (h : ∀ a ∈ range p ∩ range q, a = y) :
    Function.Injective (p.trans q) := by
  have cross (s t : I) (g : p s = q t) : t = 0 :=
    j ((h _ ⟨⟨s,g⟩,mem_range_self t⟩).trans q.source.symm)
  intro u v eq
  rw [Path.trans_apply,Path.trans_apply] at eq
  apply Subtype.ext
  split_ifs at eq with a b b
  · have r : 2 * (u : ℝ) = 2 * (v : ℝ) := congrArg Subtype.val (i eq)
    linarith
  · have r : 2 * (v : ℝ) - 1 = 0 := congrArg Subtype.val (cross _ _ eq)
    linarith
  · have r : 2 * (u : ℝ) - 1 = 0 := congrArg Subtype.val (cross _ _ eq.symm)
    linarith
  have r : 2 * (u : ℝ) - 1 = 2 * (v : ℝ) - 1 := congrArg Subtype.val (j eq)
  linarith

theorem trans (a : ArcJoin S x y) (b : ArcJoin S y z) : ArcJoin S x z := by
  rcases a with rfl|⟨p,i,u⟩
  · exact b
  rcases b with rfl|⟨q,j,v⟩
  · exact .inr ⟨p,i,u⟩
  let A := p ⁻¹' range q
  have c : IsCompact A := ((isCompact_range q.continuous).isClosed.preimage p.continuous).isCompact
  obtain ⟨t,⟨s,h⟩,low⟩ := c.exists_isLeast ⟨1,⟨0,q.source.trans p.target.symm⟩⟩
  let P := (p.subpath 0 t).cast p.source.symm rfl
  let Q := (q.subpath s 1).cast h.symm q.target.symm
  have hp : range P = p '' Icc 0 t := p.range_subpath_of_le _ _ bot_le
  have hq : range Q = q '' Icc s 1 := q.range_subpath_of_le _ _ le_top
  have subP : range P ⊆ S := hp.subset.trans ((image_subset_range _ _).trans u)
  have subQ : range Q ⊆ S := hq.subset.trans ((image_subset_range _ _).trans v)
  by_cases e : 0 = t
  · have k : x = q s := p.source.symm.trans ((congrArg p e).trans h.symm)
    have l := subpath j (show s ≤ 1 from le_top) (hq.symm.subset.trans subQ)
    rwa [← k,q.target] at l
  by_cases f : s = 1
  · have k : z = p t := q.target.symm.trans ((congrArg q f.symm).trans h)
    have l := subpath i (show 0 ≤ t from bot_le) (hp.symm.subset.trans subP)
    rwa [← k,p.source] at l
  refine .inr ⟨P.trans Q,concat_inj (p := P) (q := Q) (subpath_inj i e) (subpath_inj j f) ?_,
    by rw [Path.trans_range];exact union_subset subP subQ⟩
  rw [hp,hq]
  rintro _ ⟨⟨a,m,rfl⟩,b,_,l⟩
  exact congrArg p (le_antisymm m.2 (low (show a ∈ A from ⟨b,l⟩)))

theorem line (h : segment ℝ x y ⊆ S) : ArcJoin S x y := by
  by_cases n : x = y
  · exact .inl n
  exact .inr ⟨Path.segment x y,(AffineMap.lineMap_injective ℝ n).comp Subtype.val_injective,
    by rwa [Path.range_segment]⟩

theorem inside (c : IsPreconnected S) (o : IsOpen S) (a : x ∈ S) (b : y ∈ S) :
    ArcJoin S x y := by
  apply c.induction₂ (ArcJoin S) _ (fun _ _ _ _ _ _ => trans) (fun _ _ _ _ => symm) a b
  intro z m
  obtain ⟨r,p,k⟩ := Metric.isOpen_iff.mp o z m
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds z p)] with u l
  exact line (((convex_ball z r).segment_subset (mem_ball_self p) l).trans k)

end ArcJoin
end Xu
