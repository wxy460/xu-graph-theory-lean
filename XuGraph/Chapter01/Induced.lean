import XuGraph.Chapter01.Parts
import XuGraph.Chapter01.Relations
import Mathlib.Tactic.FinCases

namespace Xu
open Finset SimpleGraph
variable {V : Type*} {n : ℕ}

theorem subset_sum_rigid (U : Finset V) (hn : 0 < n) (small : n < #U)
    (f g : V → ℕ) (h : ∀ S ⊆ U, #S = n → ∑ x ∈ S, f x = ∑ x ∈ S, g x) :
    ∀ x ∈ U, f x = g x := by
  classical
  have compare (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) : f x + g y = f y + g x := by
    by_cases ne : y = x
    · rw [ne]
    have bound : n - 1 ≤ #((U.erase x).erase y) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hy⟩), card_erase_of_mem hx]
      omega
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq bound
    have ax : x ∉ T := fun hm => (mem_erase.mp (mem_erase.mp (ht hm)).2).1 rfl
    have ay : y ∉ T := fun hm => (mem_erase.mp (ht hm)).1 rfl
    have sub := ht.trans ((erase_subset _ _).trans (erase_subset _ _))
    have a := h _ (insert_subset hx sub) (by rw [card_insert_of_notMem ax,ct];omega)
    have b := h _ (insert_subset hy sub) (by rw [card_insert_of_notMem ay,ct];omega)
    rw [sum_insert ax,sum_insert ax] at a
    rw [sum_insert ay,sum_insert ay] at b
    omega
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq small.le
  have pos : T.Nonempty := card_pos.mp (ct.symm ▸ hn)
  intro x hx
  have a := sum_congr (s₁ := T) rfl fun y hy => compare x hx y (sub hy)
  rw [sum_add_distrib, sum_add_distrib, h T sub ct, sum_const, sum_const,
    smul_eq_mul,smul_eq_mul] at a
  exact Nat.eq_of_mul_eq_mul_left (card_pos.mpr pos) (by omega)

section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def edgesOn (S : Finset V) := #(G.induce (S : Set V)).edgeFinset

def entry (x y : V) : ℕ := if G.Adj x y then 1 else 0

theorem induced_count (S : Finset V) :
    2 * edgesOn G S = ∑ x ∈ S, ∑ y ∈ S, entry G x y := by
  let H := G.induce (S : Set V)
  rw [edgesOn, ← sum_degrees_eq_twice_card_edges, sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter,
    sum_subtype S (p := fun y => y ∈ S) (fun _ => Iff.rfl)]
  rfl

theorem add_vertex [DecidableEq V] (S : Finset V) (x : V) (hx : x ∉ S) :
    edgesOn G (insert x S) = edgesOn G S + ∑ y ∈ S, entry G x y := by
  have same (y : V) : entry G y x = entry G x y := by
    unfold entry
    simp only [G.adj_comm (u := y) (v := x)]
  have eq := induced_count G (insert x S)
  rw [sum_insert hx] at eq
  simp_rw [sum_insert hx] at eq
  rw [sum_add_distrib, ← induced_count G, sum_congr (s₁ := S) rfl (fun y _ => same y)] at eq
  have zero : entry G x x = 0 := if_neg (G.loopless.irrefl x)
  let m := S.sum (entry G x)
  change 2 * edgesOn G (insert x S) = entry G x x + m + (m + 2 * edgesOn G S) at eq
  change edgesOn G (insert x S) = edgesOn G S + m
  omega

variable [Fintype V]

theorem uniform_induced (lo : 2 ≤ n) (hi : n + 1 < Fintype.card V)
    (h : ∀ S T : Finset V, #S = n → #T = n → edgesOn G S = edgesOn G T) :
    G = ⊤ ∨ G = ⊥ := by
  classical
  have column (x y z : V) (xz : x ≠ z) (yz : y ≠ z) : G.Adj x z ↔ G.Adj y z := by
    by_cases eq : x = y
    · rw [eq]
    let U := (univ.erase x).erase y
    have sz : n - 1 < #U := by
      rw [show U = _ from rfl, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ]
      omega
    have rows : ∀ S ⊆ U, #S = n-1 → ∑ u ∈ S, entry G x u = ∑ u ∈ S, entry G y u := by
      intro S sub ct
      have ax : x ∉ S := fun hm => (mem_erase.mp (mem_erase.mp (sub hm)).2).1 rfl
      have ay : y ∉ S := fun hm => (mem_erase.mp (sub hm)).1 rfl
      have he := h (insert x S) (insert y S) (by rw [card_insert_of_notMem ax];omega)
        (by rw [card_insert_of_notMem ay];omega)
      rw [add_vertex G S x ax,add_vertex G S y ay] at he
      exact Nat.add_left_cancel he
    have hz : z ∈ U := mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.symm,mem_univ _⟩⟩
    have equal := subset_sum_rigid U (by omega) sz _ _ rows z hz
    by_cases a : G.Adj x z <;> by_cases b : G.Adj y z <;> simp [entry, a, b] at equal ⊢
  by_cases edge : ∃ x y, G.Adj x y
  · obtain ⟨x,y,xy⟩ := edge
    left
    ext u v
    rw [top_adj]
    refine ⟨Adj.ne, fun uv => ?_⟩
    by_cases ev : v = y
    · subst v; exact (column x u y xy.ne uv).mp xy
    have vy := (column x v y xy.ne ev).mp xy
    exact (column y u v (Ne.symm ev) uv).mp vy.symm
  right
  push Not at edge
  ext x y
  simp [edge x y]

end
namespace LooplessRel

variable (R : LooplessRel V)

def digraph [Nonempty V] : DGraph V {p : V × V // R.adj p.1 p.2} :=
  ⟨inferInstance, Subtype.val⟩

theorem digraph_simple [Nonempty V] : R.digraph.Simple := by
  refine ⟨?_,Subtype.val_injective⟩
  rintro ⟨⟨x,y⟩,a⟩ h
  change x = y at h
  subst y
  exact R.irrefl x a

theorem digraph_arc [Nonempty V] (x y : V) : R.digraph.Arc x y ↔ R.adj x y := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩,eq⟩
    change (a,b) = (x,y) at eq
    cases eq
    exact h
  · exact fun h => ⟨⟨(x,y),h⟩,rfl⟩

open scoped Classical in
noncomputable def arcsOn (S : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, if R.adj x y then 1 else 0

open scoped Classical in
def RegularOn (S : Finset V) : Prop :=
  ∃ k : ℕ, ∀ x ∈ S, (∑ y ∈ S, if R.adj x y then 1 else 0) = k ∧
    (∑ y ∈ S, if R.adj y x then 1 else 0) = k

def orderedFour : LooplessRel (Fin 4) := ⟨(· < ·), lt_irrefl⟩

theorem equal_arc_counts :
    (∀ S : Finset (Fin 4), #S = 2 → orderedFour.arcsOn S = 1) ∧
    ¬ orderedFour.digraph.Complete ∧ ¬ orderedFour.digraph.Edgeless := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro S hs
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hs
    rcases lt_or_gt_of_ne ne with h | h
    · simp [arcsOn, sum_pair ne, orderedFour, h, not_lt.mpr h.le]
    · simp [arcsOn, sum_pair ne, orderedFour, h, not_lt.mpr h.le]
  · have a := (orderedFour.digraph_arc 1 0).mp (h.2 _ _ (by decide))
    exact (by decide : ¬(1 : Fin 4) < 0) a
  · exact h.false ⟨(0,1),by change (0 : Fin 4) < 1; decide⟩

def oppositePair : LooplessRel (Fin 4) :=
  ⟨fun x y => x ≠ y ∧ x < 2 ∧ y < 2, fun _ h => h.1 rfl⟩

theorem pair_regular (sym : ∀ x y, R.adj x y → R.adj y x) (S : Finset V) (hs : #S = 2) :
    R.RegularOn S := by
  classical
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hs
  refine ⟨if R.adj x y then 1 else 0, ?_⟩
  intro z hz
  have eq : R.adj y x ↔ R.adj x y := ⟨sym _ _,sym _ _⟩
  rcases mem_insert.mp hz with rfl | hz
  · simp [sum_pair ne, R.irrefl, eq]
  · obtain rfl := mem_singleton.mp hz
    simp [sum_pair ne, R.irrefl, eq]

theorem regular_counterexample :
    (∀ S : Finset (Fin 4), #S = 2 → oppositePair.RegularOn S) ∧
    ¬ oppositePair.digraph.Complete ∧ ¬ oppositePair.digraph.Edgeless := by
  refine ⟨oppositePair.pair_regular (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩), fun h => ?_, fun h => ?_⟩
  · have a := (oppositePair.digraph_arc 0 2).mp (h.2 _ _ (by decide))
    exact (lt_irrefl _ a.2.2)
  · exact h.false ⟨(0,1),by unfold oppositePair; decide⟩

end LooplessRel
end Xu
