import XuGraph.Chapter03.BoundaryCycles
import XuGraph.Chapter01.GirthFive
import XuGraph.Chapter02.ForestExamples

namespace Xu.UGraph
open Finset
noncomputable section
variable {V E : Type*} {G : UGraph V E}

theorem girth_simple (s : G.Simple) : 3 ≤ Chain.girth G.step := by
  refine le_iInf fun i => ?_
  obtain ⟨n,x,p,h,rfl⟩ := i
  exact ENat.coe_le_coe.mpr (G.simple_cycle_lower s p h)

variable [Fintype V] [Fintype E]

namespace Representation
variable (R : G.PlaneGraph)

theorem face_lower_sum {a : ℕ} (h : ∀ U, a ≤ R.faceDegree U) :
    a * R.faceCount ≤ 2 * G.size := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have k := sum_le_sum (s := univ) (fun U _ => h U)
  rwa [R.face_degree_sum,sum_const,card_univ,smul_eq_mul,mul_comm,
    ← Nat.card_eq_fintype_card] at k

theorem girth_sum (h : 2 ≤ R.faceCount) {g : ℕ} (a : (g : ℕ∞) ≤ Chain.girth G.step) :
    g * R.faceCount ≤ 2 * G.size :=
  R.face_lower_sum (fun U => ENat.coe_le_coe.mp (a.trans (R.girth_le_degree h U)))

theorem girth_bound (h : 2 ≤ R.faceCount) {g : ℕ} (a : (g : ℕ∞) ≤ Chain.girth G.step) :
    g * (G.size + 2) ≤ g * G.order + 2 * G.size := by
  have t : G.size + 2 ≤ G.order + R.faceCount := by
    rw [R.euler_components]
    have := G.components_pos
    omega
  exact (Nat.mul_le_mul_left g t).trans (by
    rw [Nat.mul_add];exact Nat.add_le_add_left (R.girth_sum h a) _)

include R
theorem edge_bound (s : G.Simple) (n : 3 ≤ G.order) : G.size + 6 ≤ 3 * G.order := by
  have b := R.faces_positive
  have a := G.components_pos
  have eq := R.euler_components
  by_cases h : 2 ≤ R.faceCount
  · have c := R.girth_sum (g := 3) h (girth_simple s)
    omega
  omega

theorem bipartite_bound (s : G.Simple) (p : G.Bipartite) (n : 3 ≤ G.order) :
    G.size + 4 ≤ 2 * G.order := by
  have a := G.components_pos
  have eq := R.euler_components
  by_cases h : 2 ≤ R.faceCount
  · have c := R.girth_sum (g := 4) h (G.bipartite_girth s p)
    omega
  omega

end Representation

namespace Planar

theorem girth_inequality (p : G.Planar) {g : ℕ} (_low : 3 ≤ g)
    (h : Chain.girth G.step = g) :
    (g - 2) * G.size ≤ g * (G.order - 2) := by
  obtain ⟨R⟩ := p
  have ex : ∃ n, Chain.CycleLength G.step n := by
    by_contra no
    exact ENat.coe_ne_top g (h.symm.trans (Chain.girth_top.mpr no))
  have a := R.girth_bound (R.cycle_iff_faces.mp ex) h.ge
  rw [Nat.sub_mul,Nat.mul_sub]
  rw [Nat.mul_add] at a
  omega

theorem girth_quotient (p : G.Planar) {g : ℕ} (low : 3 ≤ g)
    (h : Chain.girth G.step = g) :
    G.size ≤ g * (G.order - 2) / (g - 2) := by
  rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
  exact p.girth_inequality low h

theorem edges (p : G.Planar) (s : G.Simple) (n : 3 ≤ G.order) :
    G.size + 6 ≤ 3 * G.order := by
  obtain ⟨R⟩ := p
  exact R.edge_bound s n

theorem bipartite_edges (p : G.Planar) (s : G.Simple) (b : G.Bipartite) (n : 3 ≤ G.order) :
    G.size + 4 ≤ 2 * G.order := by
  obtain ⟨R⟩ := p
  exact R.bipartite_bound s b n

variable [DecidableEq V]

theorem min_degree (p : G.Planar) (s : G.Simple) : G.minDegree ≤ 5 := by
  classical
  by_cases n : 3 ≤ G.order
  · by_contra! h
    have t := (Nat.mul_le_mul_left G.order (show 6 ≤ G.minDegree from h)).trans G.average_bounds.1
    have b := p.edges s n
    omega
  obtain ⟨x⟩ := G.vertices
  have l : G.minDegree ≤ G.degree x := inf'_le _ (mem_univ x)
  rw [G.simple_degree s] at l
  have a := (G.toSimpleGraph s).degree_lt_card_verts x
  unfold order at n
  omega

theorem min_girth (p : G.Planar) {k g : ℕ} (hg : (g : ℕ∞) ≤ Chain.girth G.step)
    (le : 2 * g ≤ (g-2)*k) (pos : 0 < g) (two : 2 ≤ k) : G.minDegree < k := by
  obtain ⟨R⟩ := p
  by_contra! h
  have t := (Nat.mul_le_mul_left G.order h).trans G.average_bounds.1
  have a := G.components_pos
  have eq := R.euler_components
  have m := Nat.mul_le_mul_left G.order two
  have faces : 2 ≤ R.faceCount := by omega
  have c := R.girth_bound faces hg
  have r := Nat.mul_le_mul_left (g - 2) t
  have z := Nat.mul_le_mul_left G.order le
  have hi : 2 ≤ g := by
    by_contra! lt
    rw [Nat.sub_eq_zero_of_le lt.le,zero_mul] at le
    omega
  have low : g * G.order ≤ (g-2) * G.size := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 from by decide)
    apply le_trans _ ((le_of_eq (by ring : G.order * ((g-2)*k) = (g-2)*(G.order*k))).trans
      (r.trans_eq (by ring)))
    exact le_trans (le_of_eq (by ring : 2 * (g * G.order) = G.order * (2*g))) z
  rw [Nat.sub_mul] at low
  rw [Nat.mul_add] at c
  have nt := Nat.mul_le_mul_right G.size hi
  omega

theorem degree_three (p : G.Planar) (a : 4 ≤ Chain.girth G.step) : G.minDegree ≤ 3 :=
  Nat.le_of_lt_succ (p.min_girth (g := 4) a (by decide) (by decide) (by decide))

theorem degree_two (p : G.Planar) (a : 6 ≤ Chain.girth G.step) : G.minDegree ≤ 2 :=
  Nat.le_of_lt_succ (p.min_girth (g := 6) a (by decide) (by decide) (by decide))

end Planar

theorem nonplanar_complete_five (h : G.Complete) (n : G.order = 5) : G.Nonplanar := by
  classical
  intro p
  have b := p.edges h.1 (by omega)
  have a := G.handshaking
  simp only [G.complete_degree h,sum_const,card_univ,smul_eq_mul] at a
  change G.order * (G.order - 1) = 2 * G.size at a
  rw [n] at a
  omega

theorem nonplanar_biclique_three : (biclique (Fin 3)).Nonplanar := by
  intro p
  have b := p.bipartite_edges (biclique_simple _) (biclique_coloring _) (by decide)
  exact (by decide : ¬(biclique (Fin 3)).size + 4 ≤ 2 * (biclique (Fin 3)).order) b

theorem petersen_nonplanar : petersen.Nonplanar := by
  intro p
  have b := p.girth_inequality (g := 5) (by decide) petersen_girth.2.2.1
  rw [petersen_counts.1,petersen_counts.2] at b
  omega

end
end Xu.UGraph
