import XuGraph.Chapter04.SplitCut
import XuGraph.Chapter04.PairedFlow

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x y : V} {k : ℕ} {S : Finset V}

namespace DGraph
variable (D : DGraph V E) [Fintype V] [Fintype E]

theorem split_realize (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.InnerPaths D.step x y ((D.splitBetween x y).localEdge (.inl x) (.inl y)) :=
  D.split_packing d n ((D.splitBetween x y).edge_realize (by simpa using d))

theorem vertex_realize (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.InnerPaths D.step x y (Chain.kappa D.step x y) :=
  (D.split_realize d n).mono (D.split_lower d n)

theorem vertex_menger (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.zeta D.step x y = Chain.kappa D.step x y := by
  obtain ⟨S,m,u⟩ := Chain.min_separator (R := D.step)
    (Chain.separator_exists d (fun e a => n ⟨e,a⟩))
  exact (D.vertex_realize d n).best fun _ p => (p.bound m.1).trans u.le

theorem split_equalities (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.zeta D.step x y = Chain.eta (D.splitBetween x y).step (.inl x) (.inl y) ∧
    (D.splitBetween x y).localEdge (.inl x) (.inl y) = Chain.kappa D.step x y := by
  obtain ⟨S,m,u⟩ := Chain.min_separator (R := D.step)
    (Chain.separator_exists d (fun e a => n ⟨e,a⟩))
  rw [D.vertex_menger d n,(D.splitBetween x y).edge_menger (by simpa using d)]
  have h := le_antisymm (D.split_lower d n) (((D.split_realize d n).bound m.1).trans u.le)
  exact ⟨h,h.symm⟩

theorem inner_iff (d : x ≠ y) (n : ¬ D.Arc x y) (k : ℕ) :
    Chain.InnerPaths D.step x y k ↔ ∀ T, Chain.Separator D.step x y T → k ≤ T.card := by
  refine ⟨fun h _ t => h.bound t,fun h => ?_⟩
  obtain ⟨T,m,u⟩ := Chain.min_separator (R := D.step)
    (Chain.separator_exists d (fun e a => n ⟨e,a⟩))
  exact (D.vertex_realize d n).mono ((h T m.1).trans u.le)

end DGraph

namespace UGraph
variable (G : UGraph V E)

theorem paired_arc : G.symmetric.Arc x y ↔ G.Adj x y := by
  constructor
  · rintro ⟨⟨e,b⟩,h⟩
    exact ⟨e,(G.symmetric_ends e b).symm.trans (G.symmetric.compatible h)⟩
  rintro ⟨e,t⟩
  have a : s((G.ends e).out.1,(G.ends e).out.2) = s(x,y) := (G.ends e).out_eq.trans t
  rcases Sym2.eq_iff.mp a with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨(e,false),Prod.ext i j⟩
  exact ⟨(e,true),Prod.ext j i⟩

theorem paired_avoiding : Chain.Avoiding G.symmetric.step S x y ↔ Chain.Avoiding G.step S x y := by
  unfold Chain.Avoiding
  have t (a b : V) : (∃ e, G.symmetric.step e a b) ↔ ∃ e, G.step e a b := G.paired_arc
  simp_rw [t]

theorem separator_transfer : Chain.Separator G.symmetric.step x y S ↔ Chain.Separator G.step x y S := by
  by_cases i : x ∈ S
  · simp [Chain.Separator,i]
  by_cases j : y ∈ S
  · simp [Chain.Separator,j]
  rw [Chain.separator_iff i j,Chain.separator_iff i j,G.paired_avoiding]

theorem separator_symm (h : Chain.Separator G.step x y S) : Chain.Separator G.step y x S := by
  refine ⟨h.2.1,h.1,fun p => ?_⟩
  obtain ⟨v,m,t⟩ := h.2.2 (p.reverse (fun _ _ _ a => a.trans (Sym2.eq_swap ..)))
  rw [Chain.reverse_vertices,List.mem_reverse] at m
  exact ⟨v,m,t⟩

theorem paired_kappa : Chain.kappa G.symmetric.step x y = Chain.kappa G.step x y := by
  unfold Chain.kappa
  simp_rw [G.separator_transfer]

theorem paired_path (p : G.symmetric.DirectedWalk x y) :
    ∃ q : G.Walk x y, q.Path ∧ q.vertices ⊆ p.vertices := by
  obtain ⟨r,i,_⟩ := G.paired_project p
  obtain ⟨q,m,t,_⟩ := r.erase_repetitions
  rw [i] at t
  exact ⟨q,q.simple_path (ends := G.ends) (fun _ _ _ a => a) m,t.subset⟩

theorem project_inner (d : x ≠ y) (n : ¬G.Adj x y)
    (h : Chain.InnerPaths G.symmetric.step x y k) : Chain.InnerPaths G.step x y k := by
  obtain ⟨L,rfl,_,m,_⟩ := h
  choose g b t using (fun p : G.symmetric.DirectedWalk x y => G.paired_path p)
  exact Chain.inner_map d (fun e i => n ⟨e,i⟩) m g (fun p _ => b p)
    (fun p _ q _ a v i j => a v (t p i) (t q j))

variable [Fintype V] [Fintype E]

theorem vertex_realize (d : x ≠ y) (n : ¬ G.Adj x y) :
    Chain.InnerPaths G.step x y (Chain.kappa G.step x y) := by
  rw [← G.paired_kappa]
  exact G.project_inner d n (G.symmetric.vertex_realize d (G.paired_arc.not.mpr n))

theorem vertex_menger (d : x ≠ y) (n : ¬ G.Adj x y) :
    Chain.zeta G.step x y = Chain.kappa G.step x y := by
  obtain ⟨S,m,u⟩ := Chain.min_separator (R := G.step)
    (Chain.separator_exists d (fun e a => n ⟨e,a⟩))
  exact (G.vertex_realize d n).best fun _ p => (p.bound m.1).trans u.le

theorem inner_iff (d : x ≠ y) (n : ¬ G.Adj x y) (k : ℕ) :
    Chain.InnerPaths G.step x y k ↔ ∀ T, Chain.Separator G.step x y T → k ≤ T.card := by
  refine ⟨fun h _ t => h.bound t,fun h => ?_⟩
  obtain ⟨T,m,u⟩ := Chain.min_separator (R := G.step)
    (Chain.separator_exists d (fun e a => n ⟨e,a⟩))
  exact (G.vertex_realize d n).mono ((h T m.1).trans u.le)

end UGraph
end Xu
