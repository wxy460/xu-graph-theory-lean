import XuGraph.Chapter03.PlaneDegrees

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : UGraph V E}

theorem MaximalPlanar.vertex_balance (m : G.MaximalPlanar) (n : 4 ≤ G.order) :
    (∑ k ∈ range (G.maxDegree + 1), (6 - (k : ℤ)) * ((G.degreeClass k).card : ℤ)) = 12 ∧
      ∀ k < 3, G.degreeClass k = ∅ := by
  have h (x : V) : G.degree x ≤ G.maxDegree := le_sup' G.degree (mem_univ x)
  constructor
  · unfold degreeClass
    rw [sum_by_class G.degree (fun k => 6 - (k : ℤ)) h,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,G.handshaking]
    have l := m.edges (by omega)
    unfold order at l
    omega
  intro k p
  apply eq_empty_of_forall_notMem
  intro x t
  exact p.not_ge ((mem_filter.mp t).2 ▸ m.degree_three n x)

theorem tree_balance [Nontrivial V] (h : G.Tree) :
    (∑ k ∈ range (G.maxDegree + 1), ((k : ℤ)-2) * ((G.degreeClass k).card : ℤ)) = -2 ∧
      G.degreeClass 0 = ∅ := by
  have u (x : V) : G.degree x ≤ G.maxDegree := le_sup' G.degree (mem_univ x)
  constructor
  · unfold degreeClass
    rw [sum_by_class G.degree (fun k => (k : ℤ)-2) u,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,G.handshaking]
    have l := (G.tree_size.mp h).2
    unfold order at l
    omega
  apply eq_empty_of_forall_notMem
  intro x t
  exact (G.tree_degree_positive h x).ne' (mem_filter.mp t).2

theorem Planar.small_vertices (p : G.Planar) (s : G.Simple) (n : 3 ≤ G.order) {k : ℕ}
    (h : ∀ v, 6 ≤ G.degree v + k) : 12 ≤ #{v | G.degree v ≤ 5} * k := by
  have a (v : V) : 6 ≤ G.degree v + if G.degree v ≤ 5 then k else 0 := by
    split
    · exact h v
    omega
  have b := sum_le_sum (s := univ) (fun v _ => a v)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,G.handshaking,
    ← sum_filter,sum_const,smul_eq_mul] at b
  have e := p.edges s n
  unfold order at e
  omega

theorem Planar.four_small (p : G.Planar) (s : G.Simple) (n : 4 ≤ G.order) :
    4 ≤ #{v | G.degree v ≤ 5} := by
  obtain ⟨_,T,H,i,m,a⟩ := (triangulates_iff s p).mpr (by omega)
  letI := Fintype.ofFinite T
  have u := m.2.1.small_vertices m.1 (show 3 ≤ G.order by omega) (k := 3)
    (fun v => by have t := m.degree_three n v;omega)
  have t : univ.filter (fun v => H.degree v ≤ 5) ⊆ (univ.filter fun v => G.degree v ≤ 5) := by
    intro v w
    exact mem_filter.mpr ⟨mem_univ _,(a.degree v).trans (mem_filter.mp w).2⟩
  have := card_le_card t
  omega

theorem Planar.twelve_five (p : G.Planar) (s : G.Simple) (d : G.minDegree = 5) :
    12 ≤ (G.degreeClass 5).card := by
  have l (x : V) : 5 ≤ G.degree x := d ▸ (show G.minDegree ≤ _ from inf'_le G.degree (mem_univ x))
  obtain ⟨v⟩ := G.vertices
  have n : 3 ≤ G.order := by
    have a := l v
    rw [G.simple_degree s] at a
    have b := (G.toSimpleGraph s).degree_lt_card_verts v
    unfold order;omega
  have a := p.small_vertices s n (k := 1) (fun x => by have := l x;omega)
  have b : univ.filter (fun v => G.degree v ≤ 5) = G.degreeClass 5 := by
    ext x
    simp [degreeClass]
    have := l x;omega
  rwa [mul_one,b] at a

end
end Xu.UGraph
