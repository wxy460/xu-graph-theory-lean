import XuGraph.Chapter01.GirthBounds
import XuGraph.Chapter01.OddBounds
import XuGraph.Chapter01.Isomorphisms

namespace Xu.UGraph
open Finset SimpleGraph
variable {V E W F : Type*} (G : UGraph V E) {k : ℕ} {x : V}

theorem simple_cycle_lower (s : G.Simple) (p : G.Walk x x) (h : p.IsCycle) : 3 ≤ p.length := by
  have a := G.no_length_one s p
  have b := h.1
  by_contra! lt
  have two : p.length = 2 := by omega
  cases p with
  | nil => contradiction
  | @cons _ y _ e he q =>
    have one : q.length = 1 := Nat.succ.inj two
    cases q with
    | nil => contradiction
    | @cons _ z _ f hf r =>
      have eq : z = x := r.zero_endpoints (Nat.succ.inj one)
      subst z
      have ef := s.2 (he.trans (Sym2.eq_swap.trans hf.symm))
      exact (List.nodup_cons.mp h.2.2).1 (List.mem_cons.mpr (.inl ef))

theorem bipartite_girth (s : G.Simple) (b : G.Bipartite) : 4 ≤ Chain.girth G.step := by
  refine le_iInf fun i => ?_
  obtain ⟨n,x,p,h,rfl⟩ := i
  have low := G.simple_cycle_lower s p h
  have miss : ¬Odd p.length := fun odd => G.no_odd_of_bipartite b ⟨x,p,h,odd⟩
  rw [Nat.odd_iff] at miss
  exact ENat.coe_le_coe.mpr (by omega : 4 ≤ p.length)

section
variable (V : Type*) [Nonempty V]

abbrev biclique := completeBipartite V V

theorem biclique_simple : (biclique V).Simple := by
  constructor
  · exact fun _ => (by simp [Loop,biclique,completeBipartite])
  intro a b h
  change s(Sum.inl a.1,Sum.inr a.2) = s(Sum.inl b.1,Sum.inr b.2) at h
  rcases Sym2.eq_iff.mp h with ⟨l,r⟩|⟨l,_⟩
  · exact Prod.ext (Sum.inl.inj l) (Sum.inr.inj r)
  contradiction

theorem biclique_coloring : (biclique V).Bipartite := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  refine ⟨Sum.elim (fun _ => false) (fun _ => true),?_,?_⟩
  · rintro (_|_)
    · exact ⟨.inl v,rfl⟩
    exact ⟨.inr v,rfl⟩
  rintro a b ⟨e,h⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem biclique_regular [Fintype V] [DecidableEq V] :
    (biclique V).Regular (Fintype.card V) := by
  rintro (u|v) <;> rw [degree,Fintype.sum_prod_type] <;>
    simp [biclique,completeBipartite,multiplicity,-sum_boole]

theorem biclique_girth [Nontrivial V] : Chain.girth (biclique V).step = 4 := by
  apply le_antisymm _ ((biclique V).bipartite_girth (biclique_simple V) (biclique_coloring V))
  obtain ⟨a,b,ne⟩ := exists_pair_ne V
  have back (u v : V) : (biclique V).step (u,v) (.inr v) (.inl u) := Sym2.eq_swap
  let p : (biclique V).Walk (.inl a) (.inl a) :=
    .cons (y := .inr a) (a,a) rfl (.cons (y := .inl b) (b,a) (back b a)
      (.cons (y := .inr b) (b,b) rfl (.cons (y := .inl a) (a,b) (back a b) (.nil _))))
  have nd : p.vertices.tail.Nodup := by
    change [Sum.inr a, Sum.inl b, Sum.inr b, Sum.inl a].Nodup
    simp [ne,ne.symm]
  have cyc := p.reduced_cycle (ends := (biclique V).ends) (fun _ _ _ m => m) nd
    (by decide : 0 < 4) (by decide : 4 ≠ 2)
  exact Chain.girth_le (show Chain.CycleLength (biclique V).step 4 from ⟨_,p,cyc,rfl⟩)
end

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem extremal_is_turan (s : G.Simple) (reg : G.Regular k) (hg : 4 ≤ Chain.girth G.step)
    (eq : G.order = 2*k) : Nonempty (G.toSimpleGraph s ≃g turanGraph (2*k) 2) := by
  classical
  let H := G.toSimpleGraph s
  have free := G.triangle_free s fun h =>
    (show ¬ (4:ℕ∞) ≤ (3:ℕ∞) by decide) (hg.trans (Chain.girth_le h))
  change Fintype.card V = 2*k at eq
  have count : 4 * #H.edgeFinset = Fintype.card V ^ 2 := by
    have d : ∀ x, H.degree x = k := fun x => (G.simple_degree s x).symm.trans (reg x)
    rw [show 4 = (2:ℕ)*2 by decide,mul_assoc,← H.sum_degrees_eq_twice_card_edges]
    simp only [d,sum_const,smul_eq_mul,card_univ,eq]
    ring
  have p := ((mantel_equality H free).2.mp count).2
  rw [eq] at p
  exact p

theorem girth_four_unique (s : G.Simple) (reg : G.Regular k) (hg : Chain.girth G.step = 4)
    (eq : G.order = 2*k) [NeZero k] : G.Isomorphic (biclique (Fin k)) := by
  let H := biclique (Fin k)
  have hs := biclique_simple (Fin k)
  obtain ⟨f⟩ := G.extremal_is_turan s reg hg.ge eq
  have r : H.Regular k := by simpa using biclique_regular (Fin k)
  have e : H.order = 2*k := by simp [order,two_mul]
  obtain ⟨g⟩ := H.extremal_is_turan hs r (H.bipartite_girth hs (biclique_coloring _)) e
  let i : G.toSimpleGraph s ≃g H.toSimpleGraph hs := f.trans g.symm
  exact (iso_iff s.2 hs.2).mpr ⟨i.toEquiv,fun _ _ => i.map_adj_iff.symm⟩

end Xu.UGraph
