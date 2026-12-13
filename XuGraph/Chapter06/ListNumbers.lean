import XuGraph.Chapter06.ListPaint
import XuGraph.Chapter06.TotalColor

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open ListPaint

def ListColoring (G : UGraph V E) (L : V → Finset ℕ) (c : V → ℕ) := Pick G.Adj L c

def ListEdgeColoring (G : UGraph V E) (L : E → Finset ℕ) (c : E → ℕ) := Pick G.EdgeAdj L c

def ListColorable (G : UGraph V E) (k : ℕ) := Choosable G.Adj k

def ListEdgeColorable (G : UGraph V E) (k : ℕ) := Choosable G.EdgeAdj k

noncomputable def chiList (G : UGraph V E) := ListPaint.index G.Adj

noncomputable def chiListEdge (G : UGraph V E) := ListPaint.index G.EdgeAdj

theorem list_iff (G : UGraph V E) :
    G.ListColorable k ↔ ∀ L : V → Finset ℕ, (∀ x, (L x).card = k) →
      ∃ c, G.ListColoring L c := exact_size

theorem edge_list_iff (G : UGraph V E) :
    G.ListEdgeColorable k ↔ ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      ∃ c, G.ListEdgeColoring L c := exact_size

theorem edge_list_line (G : UGraph V E) :
    G.chiListEdge = ListPaint.index G.line.Adj := rfl

theorem list_line [Nonempty E] (G : UGraph V E) :
    G.chiListEdge = (asGraph G.line).chiList := by
  simp only [chiListEdge,chiList,ListPaint.index,Choosable,Pick,asGraph_adj,line]

theorem ListColorable.fixed (h : G.ListColorable k) : G.Colorable k := Choosable.fixed h

theorem ListEdgeColorable.fixed (h : G.ListEdgeColorable k) : G.EdgeColorable k :=
  Choosable.fixed h

theorem Loopless.list_spec [Finite V] (l : G.Loopless) :
    IsLeast {i | G.ListColorable i} G.chiList :=
  ListPaint.spec (R := G.Adj) (fun _ _ => G.adj_symm) (fun _ _ => l.ne)

theorem edge_list_spec [Finite E] (G : UGraph V E) :
    IsLeast {i | G.ListEdgeColorable i} G.chiListEdge :=
  ListPaint.spec (R := G.line.Adj) (fun _ _ h => h.symm) (fun _ _ h => h.ne)

theorem Loopless.list_le [Finite V] (l : G.Loopless) :
    G.chiList ≤ k ↔ G.ListColorable k :=
  ⟨fun a => Choosable.mono l.list_spec.1 a,fun h => l.list_spec.2 h⟩

theorem edge_list_le [Finite E] : G.chiListEdge ≤ k ↔ G.ListEdgeColorable k :=
  ⟨fun a => Choosable.mono G.edge_list_spec.1 a,fun h => G.edge_list_spec.2 h⟩

theorem Loopless.list_lower [Finite V] (l : G.Loopless) : G.chi ≤ G.chiList :=
  l.chi_le.mpr (ListColorable.fixed l.list_spec.1)

theorem edge_list_lower [Finite E] (G : UGraph V E) : G.chiEdge ≤ G.chiListEdge :=
  chiEdge_le.mpr (ListEdgeColorable.fixed G.edge_list_spec.1)

theorem neighbor_le [Fintype V] [Fintype E] [DecidableEq V] (l : G.Loopless) (x : V) :
    (Finset.univ.filter (G.Adj x)).card ≤ G.degree x := by
  let N := Finset.univ.filter (G.Adj x)
  have h (y : V) (hy : y ∈ N) : ∃ e, G.ends e = s(x,y) := (Finset.mem_filter.mp hy).2
  cases isEmpty_or_nonempty E with
  | inl a =>
    have q : N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y m =>
      isEmptyElim (h y m).choose
    change N.card ≤ _
    simp [q]
  | inr a =>
    choose! i t using h
    rw [← G.incident_card l]
    refine Finset.card_le_card_of_injOn i ?_ ?_
    · intro y m
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Inc,t y m]⟩
    intro y a z b p
    have q := t y a
    rw [p,t z b] at q
    rcases Sym2.eq_iff.mp q.symm with h|h
    · exact h.2
    exact h.2.trans h.1

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem Loopless.list_upper (l : G.Loopless) : G.chiList ≤ G.maxDegree+1 :=
  l.list_le.mpr (ListPaint.greedy (R := G.Adj) (fun _ _ => G.adj_symm) (fun _ _ => l.ne)
    fun x => Nat.lt_succ_of_le ((neighbor_le l x).trans (G.degree_top x)))

theorem line_list_degree (l : G.Loopless) (e : E) :
    (Finset.univ.filter (G.EdgeAdj e)).card + 2 ≤ 2 * G.maxDegree := by
  obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
  have b : G.ends e = s(x,y) := a.symm
  have t : Finset.univ.filter (G.EdgeAdj e) ⊆
      (G.incidentEdges x).erase e ∪ (G.incidentEdges y).erase e := by
    intro f i
    obtain ⟨n,w⟩ := (G.line_adj b).mp (Finset.mem_filter.mp i).2
    exact Finset.mem_union.mpr (w.imp
      (fun u => Finset.mem_erase.mpr ⟨n.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩)
      (fun u => Finset.mem_erase.mpr ⟨n.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩))
  have h := (Finset.card_le_card t).trans (Finset.card_union_le ..)
  have small (z : V) (i : G.Inc e z) : ((G.incidentEdges z).erase e).card + 1 ≤ G.maxDegree := by
    have m : e ∈ G.incidentEdges z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i⟩
    rw [Finset.card_erase_add_one m,G.incident_card l]
    exact G.degree_top _
  have p := small x (by simp [Inc,b])
  have q := small y (by simp [Inc,b])
  omega

theorem Loopless.edge_list_upper (l : G.Loopless) :
    G.chiListEdge ≤ 2 * G.maxDegree - 1 := by
  apply edge_list_le.mpr
  apply ListPaint.greedy (R := G.EdgeAdj) (fun _ _ h => G.line.symm h) (fun _ _ a => a.1)
  intro e
  have h := line_list_degree l e
  omega

theorem Loopless.edge_list_strict [Nonempty E] (l : G.Loopless) :
    G.chiListEdge + 1 ≤ 2 * G.maxDegree ∧ G.chiListEdge < 2 * G.chiEdge := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have t := line_list_degree l e
  have p := l.edge_list_upper
  have q := l.edge_lower
  omega

end Xu.UGraph
