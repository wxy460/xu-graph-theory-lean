import XuGraph.Chapter03.BookGrids
import XuGraph.Chapter03.Triangulation
import XuGraph.Chapter01.HamiltonFigures

namespace Xu.Grid
open UGraph Finset
open scoped Classical

theorem fig34Maximal : (graph fig34E).MaximalPlanar :=
  maximal_of_size fig34Planar.1 fig34Planar.2.planar (by decide) (by decide)

theorem fig35Maximal : (graph fig35E).MaximalPlanar :=
  maximal_of_size fig35Planar.1 fig35Planar.2.planar (by decide) (by decide)

theorem herschel_eq : graph herschelE = Hamilton.herschel :=
  UGraph.ext (funext (by decide +kernel))

theorem herschel_example : Hamilton.herschel.StraightPlanar ∧ Hamilton.herschel.Bipartite ∧
    Hamilton.herschel.order = 11 ∧ Hamilton.herschel.NonHamiltonian :=
  ⟨herschel_eq ▸ herschelPlanar.2,Hamilton.herschel_bipartite,Hamilton.herschel_nonhamiltonian⟩

theorem isolated : ¬(graph isolateE).Connected := by
  intro h
  obtain ⟨e,x,hx,y,_,k⟩ := (graph isolateE).connected_iff_cut.mp h {3}
    (Set.singleton_nonempty _) ⟨0,by decide⟩
  have f : ∀ e, (graph isolateE).ends e ≠ s(3,y) := by
    have g : ∀ z e, (graph isolateE).ends e ≠ s(3,z) := by decide +kernel
    exact g y
  obtain rfl : x = 3 := hx
  exact f e k

theorem triangular_counterexample :
    let G := graph isolateE
    let R := drawing isolateOK
    G.Simple ∧ G.order = 4 ∧ G.size = 3 ∧ R.faceCount = 2 ∧
      (∀ U, R.faceDegree U = 3) ∧ ¬G.MaximalPlanar := by
  intro G R
  have n : G.order = 4 := by decide
  have m : G.size = 3 := by decide
  have k : G.components ≠ 1 := mt G.connected_iff_one.mpr isolated
  have p := G.components_pos
  dsimp only [G] at k p n m
  have q := R.euler_components
  have h : 2 ≤ R.faceCount := by omega
  have lo (U : R.Face) : 3 ≤ R.faceDegree U :=
    ENat.coe_le_coe.mp (le_trans (girth_simple isolatePlanar.1) (R.girth_le_degree h U))
  have u := R.face_lower_sum lo
  refine ⟨isolatePlanar.1,n,m,by omega,fun U => le_antisymm ?_ (lo U),
    fun a => isolated (R.maximal_connected a)⟩
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  by_contra! lt
  have r := sum_lt_sum (s := univ) (fun W _ => lo W) ⟨U,mem_univ U,lt⟩
  rw [R.face_degree_sum,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at r
  unfold Representation.faceCount at h
  omega

end Xu.Grid
