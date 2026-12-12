import XuGraph.Chapter03.DualFaces
import XuGraph.Chapter02.CutSize

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E]

theorem cubic_simple [DecidableEq V] (h : G.Cubic) (l : ∀ e, ¬ G.Loop e)
    (k : 3 ≤ G.order) (c : G.Connected)
    (m : ∀ S : Set V, (G.cutFin S).Nonempty → 3 ≤ (G.cutFin S).card) : G.Simple := by
  classical
  refine ⟨l,fun e f t => ?_⟩
  by_contra d
  obtain ⟨⟨a,b⟩,q⟩ := Sym2.mk_surjective (G.ends e)
  have p : G.ends e = s(a,b) := q.symm
  have n : a ≠ b := fun w => l e (by rw [Loop,p,Sym2.mk_isDiag_iff];exact w)
  let S : Finset V := {a,b}
  have y : (S : Set V)ᶜ.Nonempty := by
    by_contra v
    have w : (univ : Finset V) ⊆ S := fun i _ => by_contra fun j => v ⟨i,j⟩
    have r := card_le_card w
    rw [card_univ,show S.card = 2 from card_pair n] at r
    exact (by omega : ¬G.order ≤ 2) r
  obtain ⟨i,w⟩ := G.connected_iff_cut.mp c ↑S ⟨a,mem_insert_self ..⟩ y
  have u := m _ ⟨i,G.mem_cutFin.mpr w⟩
  have v : ({e,f} : Finset E) ⊆ G.internalEdges S := by
    rw [insert_subset_iff,singleton_subset_iff,G.internal_ends S p,G.internal_ends S (t.symm.trans p)]
    simp [S]
  have z := card_le_card v
  rw [card_pair d] at z
  have j := G.cut_degree_sum S
  rw [show (∑ i ∈ S, G.degree i) = 6 by
    rw [show S = {a,b} from rfl,sum_pair n,h a,h b]] at j
  omega

namespace Representation
variable (R : G.PlaneGraph)

theorem dual_cut_lower (s : G.Simple) (U : Set R.Face) (k : (R.dual.cutFin U).Nonempty) :
    3 ≤ (R.dual.cutFin U).card := by
  classical
  obtain ⟨e,m⟩ := k
  obtain ⟨B,b,_,c⟩ := G.cycle_in_even
    ((R.dual_even_cut _).mpr ⟨U,fun _ => R.dual.mem_cutFin⟩) m
  exact (simple_cycle_length s c).trans (card_le_card b)

theorem dual_no_bridge (s : G.Simple) (e : E) : ¬ R.dual.Bridge e := by
  classical
  intro a
  obtain ⟨U,u⟩ := R.dual.bridge_cut a
  have z : R.dual.cutFin U = {e} := by ext i;rw [R.dual.mem_cutFin,u];simp
  have b := R.dual_cut_lower s U (by rw [z];exact singleton_nonempty e)
  rw [z,card_singleton] at b
  omega

theorem dual_cubic [DecidableEq R.Face] (s : Triangulation R) (n : 3 ≤ G.order) :
    R.dual.Cubic := fun U => (R.dual_degree U).trans (R.maximal_triangles s n U).2.2

theorem dual_triangulation [DecidableEq R.Face] (s : Triangulation R) (n : 4 ≤ G.order) :
    R.dual.Simple ∧ R.dual.Cubic ∧ (∀ e, ¬R.dual.Bridge e) := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have h : 3 ≤ G.order := by omega
  have m : 3 ≤ R.dual.order := by
    rw [R.dual_order]
    have r := R.euler (R.maximal_connected s)
    have j := MaximalPlanar.edges s h
    omega
  exact ⟨cubic_simple (R.dual_cubic s h) (R.maximal_loopless s h) m R.dual_connected
    (R.dual_cut_lower s.1),R.dual_cubic s h,R.dual_no_bridge s.1⟩

theorem dual_triangle (s : Triangulation R) (n : G.order = 3) : ¬R.dual.Simple := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  classical
  intro a
  have r := R.euler (R.maximal_connected s)
  have j := MaximalPlanar.edges s n.ge
  have b := R.dual.size_bound a
  rw [R.dual_order,R.dual_size,show R.faceCount = 2 by omega] at b
  omega

end Representation
end Xu.UGraph

namespace Xu.Grid
open UGraph

def triE (e : Fin 3) : Fin 3 × Fin 3 := ![(0,1),(1,2),(2,0)] e
def triP (v : Fin 3) : Point := ![(0,0),(2,0),(1,2)] v

theorem triOK : test triE triP := by decide +kernel

theorem triangle_triangulation : Triangulation (drawing triOK) ∧ ¬(drawing triOK).dual.Simple := by
  have h : (graph triE).MaximalPlanar :=
    maximal_of_size (simple triOK) (straight triOK).planar (by decide) (by decide)
  exact ⟨h,(drawing triOK).dual_triangle h (by decide)⟩

end Xu.Grid
