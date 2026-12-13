import XuGraph.Chapter04.TerminalCurrent
import XuGraph.Chapter04.CurrentCorners
import XuGraph.Chapter04.TileLines

namespace Xu.DGraph
open Finset Tiling
open scoped Classical
noncomputable section
variable {V E W : Type*} (D : DGraph V E) (K : DGraph W (Option E)) (p : V → ℝ) (q : W → ℝ)
    (x y : V) (g : E → ℝ)

def currentTile (i : E) : Tile :=
  ⟨min (q (K.tail (some i))) (q (K.head (some i))),
    min (p x - p (D.tail i)) (p x - p (D.head i)),|g i|⟩

variable {x y p g} [Fintype E] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {σ : ℝ} {s : Option E → ℝ}

theorem current_cover (m : (D.terminalGraph x y).Coherent K s)
    (w : 0 < σ) (f : D.potentialDiff p = g)
    (l : K.potentialDiff q = fun i => s i * terminalCurrent σ g i)
    (a : min (q (K.tail none)) (q (K.head none)) = 0) :
    Cover (D.currentTile K p q x g) (live g) 0 σ 0 (p x - p y) := by
  apply of_corners
  intro u v
  let T := D.currentTile K p q x g
  let A := D.terminalGraph x y
  let X (w) := if q w = u then (1 : ℝ) else 0
  let Y (z) := if p x - p z = v then (1 : ℝ) else 0
  let F (e) := K.potentialDiff X e * (s e * A.potentialDiff Y e)
  let B (i : E) := jump (T i).left (T i).right u * jump (T i).top (T i).bottom v
  have zero : ∑ i, F i = 0 := Coherent.dot A K m Y X
  obtain ⟨k,_⟩ := m
  have base : F none = jump 0 σ u * jump 0 (p x - p y) v := by
    change jump (q (K.tail none)) (q (K.head none)) u *
      (s none * jump (p x - p x) (p x - p y) v) = _
    rw [sub_self]
    exact outer_product (k none) w (congrFun l none) a u v
  have step (i) : F (some i) = -B i := by
    have z : (p x - p (D.head i)) - (p x - p (D.tail i)) = g i := by
      rw [sub_sub_sub_cancel_left];exact congrFun f i
    exact corner_product (k (some i)) (a := q (K.tail (some i))) (b := q (K.head (some i)))
      (congrFun l (some i)) z u v
  rw [Fintype.sum_option,base] at zero
  simp only [step,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at zero
  change ∑ i ∈ live g, B i = _
  rw [zero]
  apply sum_subset (subset_univ _)
  intro i _ n
  have e : g i = 0 := by simpa [live] using n
  have d : (T i).right = (T i).left := by simp [T,currentTile,Tile.right,e]
  unfold B
  rw [d,jump,sub_self,zero_mul]

theorem current_pieces (d : x ≠ y) (j : (D.terminalGraph x y).underlying.ThreeConnected)
    (r : (D.terminalGraph x y).underlying.Planar) (h : D.Current x y σ g)
    (w : 0 < σ) (f : D.potentialDiff p = g) :
    ∃ t : E → Tile, Tiles t (live g) 0 σ 0 (p x - p y) ∧
      (∀ i, (t i).side = |g i|) ∧
      ∀ i, (t i).top = min (p x - p (D.tail i)) (p x - p (D.head i)) := by
  let A := D.terminalGraph x y
  obtain ⟨R⟩ := r
  letI := R.faces_finite
  letI : Fintype R.Face := Fintype.ofFinite _
  let B := A.acrossFaces R
  obtain ⟨s,m⟩ := A.signed_dual R j
  obtain ⟨q,l⟩ := Coherent.dual A B m (D.terminal_cycle h d j.2.1)
  let u := min (q (B.tail none)) (q (B.head none))
  let q' (a) := q a - u
  have l' : B.potentialDiff q' = fun i => s i * terminalCurrent σ g i := by
    funext i
    change (q (B.tail i) - u) - (q (B.head i) - u) = _
    rw [sub_sub_sub_cancel_right]
    exact congrFun l i
  have b : min (q' (B.tail none)) (q' (B.head none)) = 0 := by
    unfold q' u
    rcases le_total (q (B.tail none)) (q (B.head none)) with e|e
    · rw [min_eq_left e,sub_self,min_eq_left (sub_nonneg.mpr e)]
    rw [min_eq_right e,sub_self,min_eq_right (sub_nonneg.mpr e)]
  exact ⟨_,(D.current_cover B q' m w f l' b).positive w (D.positive_drop d j.2.1 h w f)
    (fun _ t => abs_pos.mpr (mem_filter.mp t).2),fun _ => rfl,fun _ => rfl⟩

theorem current_rectangle (d : x ≠ y) (j : (D.terminalGraph x y).underlying.ThreeConnected)
    (r : (D.terminalGraph x y).underlying.Planar) (h : D.Current x y σ g) (w : 0 < σ) :
    ∃ (p : V → ℝ) (T : Squared ↥(live g)), D.potentialDiff p = g ∧
      T.width = σ ∧ T.height = p x - p y ∧ ∀ i, T.current i = |g i.val| ∧
        (T.tile i).top = min (p x - p (D.tail i.val)) (p x - p (D.head i.val)) := by
  obtain ⟨p,f⟩ := h.1
  obtain ⟨t,u,v,k⟩ := D.current_pieces d j r h w f
  have b : 2 ≤ Fintype.card ↥(live g) := by rw [Fintype.card_coe]; exact D.live_count d j h w
  have z : Tiles (fun i : ↥(live g) => t i.val) univ 0 σ 0 (p x - p y) := by
    refine ⟨w,u.tall,fun i _ => u.fits _ i.property,fun a b => ?_⟩
    rw [← u.cover a b]
    exact (sum_subtype _ (fun _ => Iff.rfl) (fun i => (t i).X a * (t i).Y b)).symm
  exact ⟨p,⟨_,_,_,b,z⟩,f,rfl,rfl,fun i => ⟨v _,k _⟩⟩

end
end Xu.DGraph

namespace Xu.CapacityNetwork
open Tiling DGraph
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (N : CapacityNetwork V E) {g : E → ℝ}

theorem squared (j : (N.graph.terminalGraph N.source N.sink).underlying.ThreeConnected)
    (r : (N.graph.terminalGraph N.source N.sink).underlying.Planar)
    (h : N.Flow g) (k : N.graph.CutVector g) (v : 0 < N.value g) :
    ∃ (p : V → ℝ) (T : Squared ↥(live g)), N.graph.potentialDiff p = g ∧
      T.width = N.value g ∧ T.height = p N.source - p N.sink ∧
        ∀ i, T.current i = g i.val ∧ (T.tile i).top = p N.source - p (N.graph.tail i.val) := by
  obtain ⟨p,T,f,a,b,m⟩ := N.graph.current_rectangle N.distinct j r (current h k) v
  refine ⟨p,T,f,a,b,fun i => ⟨(m i).1.trans (abs_of_nonneg (h.1 _).1),(m i).2.trans ?_⟩⟩
  have q : p (N.graph.tail i.val) - p (N.graph.head i.val) = g i.val := congrFun f _
  exact min_eq_left (sub_le_sub_left (sub_nonneg.mp (q.symm ▸ (h.1 i.val).1)) _)

theorem squared_positive (j : (N.graph.terminalGraph N.source N.sink).underlying.ThreeConnected)
    (r : (N.graph.terminalGraph N.source N.sink).underlying.Planar)
    (h : N.Flow g) (k : N.graph.CutVector g) (v : 0 < N.value g) (pos : ∀ e, 0 < g e) :
    ∃ T : Squared E, T.width = N.value g ∧ T.current = g := by
  obtain ⟨p,f⟩ := k
  obtain ⟨t,u,m,_⟩ := N.graph.current_pieces N.distinct j r (current h ⟨p,f⟩) v f
  have e : live g = Finset.univ := by ext; simp [live,fun i => (pos i).ne']
  have z := N.graph.live_count N.distinct j (current h ⟨p,f⟩) v
  rw [e] at u z
  rw [Finset.card_univ] at z
  exact ⟨⟨_,_,_,z,u⟩,rfl,funext fun i => (m i).trans (abs_of_pos (pos i))⟩

end Xu.CapacityNetwork
