import XuGraph.Chapter01.GirthBranches

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E) {g k r : ℕ}

theorem girth_adj (hg : Chain.girth G.step = g) : ∃ x y, G.Adj x y := by
  have h : ¬Chain.Acyclic G.step := fun a =>
    ENat.coe_ne_top g (hg.symm.trans (Chain.girth_top.mpr a))
  obtain ⟨_,x,p,hp,_⟩ := not_not.mp h
  cases p with
  | nil => exact (Nat.lt_irrefl 0 hp.1).elim
  | @cons _ y _ e a _ => exact ⟨x,y,e,a⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem vertex_bound (s : G.Simple) (reg : G.Regular k)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r < g) :
    undirectedMoore k r ≤ G.order := by
  obtain ⟨x⟩ := G.vertices
  cases r with
  | zero =>
    simpa [undirectedMoore,order] using Fintype.card_pos_iff.mpr G.vertices
  | succ r =>
    have sm : 2*r+2 < g := by omega
    let T := G.lastSet x
    have ct : #T = k := (G.lastSet_card s x).trans (reg _)
    have lo (z : V) (hz : z ∈ T) : (∑ i ∈ range (r+1), (k-1)^i) ≤ #(G.branch z x r) :=
      G.branch_bound s reg (G.adj_symm (mem_filter.mp hz).2) hg (by omega)
    have b := card_nsmul_le_sum T _ _ lo
    rw [smul_eq_mul,ct] at b
    have le := card_le_univ (insert x (T.biUnion fun z => G.branch z x r))
    rw [G.branch_union x T (Subset.refl _) hg sm] at le
    unfold undirectedMoore order
    omega

theorem edge_bound (s : G.Simple) (reg : G.Regular k) {x y : V} (a : G.Adj x y)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r+1 < g) :
    2 * (∑ i ∈ range (r+1), (k-1)^i) ≤ G.order := by
  have left := G.branch_bound s reg a hg (by omega : 2*r < g)
  have right := G.branch_bound s reg (G.adj_symm a) hg (by omega : 2*r < g)
  rw [two_mul]
  refine (add_le_add left right).trans ?_
  rw [← card_union_of_disjoint (G.opposite_branches a hg small)]
  exact card_le_univ _

theorem odd_girth_bound (s : G.Simple) (reg : G.Regular k)
    (hg : Chain.girth G.step = ↑(2*r+1 : ℕ)) :
    1 + k * (∑ i ∈ range r, (k-1)^i) ≤ G.order :=
  G.vertex_bound s reg hg.ge (Nat.lt_succ_self _)

theorem even_girth_bound (s : G.Simple) (reg : G.Regular k)
    (hg : Chain.girth G.step = ↑(2*r+2 : ℕ)) :
    2 * (∑ i ∈ range (r+1), (k-1)^i) ≤ G.order := by
  obtain ⟨x,y,a⟩ := G.girth_adj hg
  exact G.edge_bound s reg a hg.ge (Nat.lt_succ_self _)

theorem girth_four_bound (s : G.Simple) (reg : G.Regular k) (hg : Chain.girth G.step = 4) :
    2*k ≤ G.order := by
  have h := G.even_girth_bound (r := 1) s reg (by simpa using hg)
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one] at h
  omega

theorem moore_two (k : ℕ) : undirectedMoore k 2 = k^2 + 1 := by
  cases k with
  | zero => simp [undirectedMoore]
  | succ m =>
    simp only [undirectedMoore,sum_range_succ,sum_range_zero,pow_zero,pow_one,Nat.add_sub_cancel]
    ring

theorem girth_five_bound (s : G.Simple) (reg : G.Regular k) (hg : 5 ≤ Chain.girth G.step) :
    k^2+1 ≤ G.order := by
  rw [← moore_two]
  exact G.vertex_bound (g := 5) s reg (by simpa using hg) (by decide)

theorem regular_max (reg : G.Regular k) : G.maxDegree = k := by
  obtain ⟨x⟩ := G.vertices
  apply le_antisymm
  · exact sup'_le ⟨x,mem_univ x⟩ _ fun v _ => (reg v).le
  exact (reg x).symm.trans_le (le_sup' G.degree (mem_univ _))

theorem girth_five_diameter_two (s : G.Simple) (reg : G.Regular k)
    (hg : Chain.girth G.step = 5) (hd : G.diameter = 2) : G.order = k^2+1 := by
  refine le_antisymm ?_ (G.girth_five_bound s reg hg.ge)
  rw [← moore_two,← G.regular_max reg]
  exact G.moore_bound (by simpa using hd.le)

end Xu.UGraph
