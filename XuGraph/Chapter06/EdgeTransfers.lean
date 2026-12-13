import XuGraph.Chapter06.VizingAdjacency

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable [Fintype V] [Fintype E] [DecidableEq V]

noncomputable def busy (G : UGraph V E) :=
  univ.filter fun x => ∃ y, G.Adj x y

omit [Fintype E] [DecidableEq V] in
@[simp] theorem mem_busy : x ∈ G.busy ↔ ∃ y, G.Adj x y := by simp [busy]

omit [Fintype E] [DecidableEq V] in
theorem near_busy (G : UGraph V E) (x : V) : G.near x ⊆ G.busy :=
  fun _ t => mem_busy.mpr ⟨x,G.adj_symm (mem_near.mp t)⟩

omit [Fintype E] [DecidableEq V] in
theorem reverse_sum (G : UGraph V E) (f : V → V → ℕ) :
    ∑ x, ∑ y ∈ G.near x, f x y = ∑ x, ∑ y ∈ G.near x, f y x := by
  simp only [near,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [show G.Adj x y ↔ G.Adj y x from ⟨G.adj_symm,G.adj_symm⟩]

theorem simple_support_bound (s : G.Simple) : G.maxDegree ≤ G.busy.card := by
  refine sup'_le (univ_nonempty_iff.mpr G.vertices) _ fun x _ => ?_
  rw [← s.near_card x]
  exact card_le_card (G.near_busy x)

theorem Planar.busy_edges (p : G.Planar) (s : G.Simple) (d : 3 ≤ G.maxDegree) :
    G.size + 6 ≤ 3*G.busy.card := by
  have a : G.internalEdges G.busy = univ := by
    apply eq_univ_of_forall
    intro e
    obtain ⟨⟨x,y⟩,r⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = _ at r
    rw [G.internal_ends _ r.symm]
    exact ⟨mem_busy.mpr ⟨y,e,r.symm⟩,mem_busy.mpr ⟨x,G.adj_symm ⟨e,r.symm⟩⟩⟩
  have t := p.internal_bound s _ (d.trans (simple_support_bound s))
  rwa [a,card_univ] at t

theorem transfer_bound (u : ℕ) (h : 0 < u) (f : V → V → ℕ)
    (ok : ∀ x ∈ G.busy, 6*u + ∑ y ∈ G.near x, f x y ≤
      u * G.degree x + ∑ y ∈ G.near x, f y x) :
    3 * G.busy.card ≤ G.size := by
  have a (x : V) : (if x ∈ G.busy then 6*u else 0) + ∑ y ∈ G.near x, f x y ≤
      u * G.degree x + ∑ y ∈ G.near x, f y x := by
    by_cases p : x ∈ G.busy
    · rw [if_pos p]
      exact ok x p
    have e : G.near x = ∅ := eq_empty_of_forall_notMem fun y t =>
      p (mem_busy.mpr ⟨y,mem_near.mp t⟩)
    simp [e,p]
  have t := sum_le_sum (s := univ) fun x _ => a x
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,G.handshaking,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,G.reverse_sum f] at t
  have r := Nat.le_of_add_le_add_right t
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*u by omega)
  convert r using 1 <;> ring

theorem Planar.no_transfers (p : G.Planar) (s : G.Simple) (d : 3 ≤ G.maxDegree)
    (u : ℕ) (h : 0 < u) (f : V → V → ℕ)
    (ok : ∀ x ∈ G.busy, 6*u + ∑ y ∈ G.near x, f x y ≤
      u * G.degree x + ∑ y ∈ G.near x, f y x) : False := by
  have a := transfer_bound u h f ok
  have b := p.busy_edges s d
  omega

end Xu.UGraph
