import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.NormNum

namespace Xu
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

def SpanningBiclique :=
  ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, G.Adj x y

theorem SpanningBiclique.diameter (h : SpanningBiclique G) : G.ediam ≤ 2 := by
  obtain ⟨S,⟨a,ha⟩,⟨b,hb⟩,all⟩ := h
  have near {x y z : V} (p : G.Adj x z) (q : G.Adj y z) : G.edist x y ≤ 2 := by
    refine (SimpleGraph.edist_triangle (v := z)).trans ?_
    rw [edist_eq_one_iff_adj.mpr p,edist_eq_one_iff_adj.mpr q.symm]
    norm_num
  have one {x y : V} (p : G.Adj x y) : G.edist x y ≤ 2 :=
    (edist_eq_one_iff_adj.mpr p).le.trans (by norm_num)
  apply ediam_le_iff.mpr
  intro x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact near (all x hx b hb) (all y hy b hb)
  · exact one (all x hx y hy)
  · exact one (all y hy x hx).symm
  · exact near (all a ha x hx).symm (all a ha y hy).symm

variable [Nonempty V]

theorem disconnected_iff_compl_biclique : ¬ G.Connected ↔ SpanningBiclique Gᶜ := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty V›
    have miss : ¬ ∀ y, G.Reachable x y :=
      fun r => h ((G.connected_iff_exists_forall_reachable).mpr ⟨x,r⟩)
    obtain ⟨y,hy⟩ := not_forall.mp miss
    refine ⟨{v | G.Reachable x v},⟨x,.refl x⟩,⟨y,hy⟩,?_⟩
    intro a ha b hb
    exact (G.compl_adj a b).mpr ⟨fun e => hb (e ▸ ha),fun p => hb (Reachable.trans ha p.reachable)⟩
  · rintro ⟨S,⟨x,hx⟩,⟨y,hy⟩,all⟩ c
    have closed {a b : V} (p : G.Walk a b) : a ∈ S → b ∈ S := by
      induction p with
      | nil => exact id
      | @cons a b _ ab _ ih =>
        exact fun ha => ih (by_contra fun hb => ((G.compl_adj _ _).mp (all _ ha _ hb)).2 ab)
    obtain ⟨p⟩ := c x y
    exact hy (closed p hx)

theorem complement_of_disconnected (h : ¬G.Connected) : Gᶜ.Connected ∧ Gᶜ.ediam ≤ 2 := by
  have le := SpanningBiclique.diameter _ ((disconnected_iff_compl_biclique G).mp h)
  exact ⟨connected_of_ediam_ne_top (ne_top_of_le_ne_top (by norm_num) le),le⟩

theorem connected_both_iff :
    G.Connected ∧ Gᶜ.Connected ↔ ¬SpanningBiclique G ∧ ¬SpanningBiclique Gᶜ := by
  have l := disconnected_iff_compl_biclique G
  have r := disconnected_iff_compl_biclique Gᶜ
  rw [compl_compl] at r
  exact (and_congr (not_iff_not.mp (l.trans not_not.symm))
    (not_iff_not.mp (r.trans not_not.symm))).trans and_comm

omit [Nonempty V] in
theorem complement_diameter (h : 3 < G.ediam) : Gᶜ.ediam < 3 := by
  suffices Gᶜ.ediam ≤ 2 from this.trans_lt (by norm_num)
  apply ediam_le_iff.mpr
  intro x y
  by_contra! far
  obtain ⟨ne,no,empty⟩ := two_lt_edist_iff.mp far
  have xy : G.Adj x y := by_contra fun n => no ((G.compl_adj x y).mpr ⟨ne,n⟩)
  have close (v : V) : G.edist x v ≤ 1 ∨ G.edist y v ≤ 1 := by
    by_contra! n
    have a := mt edist_le_one_iff_adj_or_eq.mpr (not_le.mpr n.1)
    have b := mt edist_le_one_iff_adj_or_eq.mpr (not_le.mpr n.2)
    have m : v ∈ Gᶜ.commonNeighbors x y := Gᶜ.mem_commonNeighbors.mpr
      ⟨(G.compl_adj _ _).mpr ⟨fun e => a (.inr e),fun e => a (.inl e)⟩,
       (G.compl_adj _ _).mpr ⟨fun e => b (.inr e),fun e => b (.inl e)⟩⟩
    rw [empty] at m
    exact m
  have via {a b u v : V} (p : G.edist a u ≤ 1) (q : G.edist b v ≤ 1)
      (r : G.edist a b ≤ 1) : G.edist u v ≤ 3 := by
    rw [edist_comm] at p
    exact (SimpleGraph.edist_triangle (v := a)).trans ((add_le_add p
      ((SimpleGraph.edist_triangle (v := b)).trans (add_le_add r q))).trans (by norm_num))
  refine h.not_ge (ediam_le_iff.mpr ?_)
  intro u v
  rcases close u with a | a <;> rcases close v with b | b
  · exact via a b (by simp)
  · exact via a b (edist_eq_one_iff_adj.mpr xy).le
  · exact via a b (edist_eq_one_iff_adj.mpr xy.symm).le
  · exact via a b (by simp)

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

theorem size_of_diameter_two (h : G.ediam = 2) (hd : G.maxDegree = Fintype.card V - 2) :
    2 * Fintype.card V - 4 ≤ G.edgeFinset.card := by
  haveI := nontrivial_of_ediam_ne_zero (G := G) (by rw [h]; norm_num)
  have n := Fintype.one_lt_card (α := V)
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  have pos : 0 < Gᶜ.degree x := by rw [G.degree_compl,← hx,hd];omega
  obtain ⟨z,hz⟩ := (Gᶜ.degree_pos_iff_exists_adj x).mp pos
  obtain ⟨xz,no⟩ := (G.compl_adj _ _).mp hz
  have step (a : G.neighborSet x) :
      ∃ b, G.Adj a.val b ∧ b ≠ x ∧ (b = z ∨ ¬ G.Adj a.val z ∧ G.Adj b z) := by
    have ax : G.Adj x a.val := a.property
    by_cases az : G.Adj a.val z
    · exact ⟨z,az,xz.symm,.inl rfl⟩
    have near : G.edist a.val z ≤ 2 := ediam_le_iff.mp h.le _ _
    have ne : a.val ≠ z := fun e => no (e ▸ ax)
    have eq : G.edist a.val z = 2 := by
      apply le_antisymm near
      by_contra! lt
      exact (edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_succ lt)).elim az ne
    obtain ⟨b,hb⟩ := (edist_eq_two_iff.mp eq).2.2
    obtain ⟨ab,zb⟩ := G.mem_commonNeighbors.mp hb
    exact ⟨b,ab,fun e => no (e ▸ zb.symm),.inr ⟨az,zb.symm⟩⟩
  choose f adj nfx next using step
  let e : Bool × G.neighborSet x → G.edgeSet
    | (false,a) => ⟨s(x,a.val),G.mem_edgeSet.mpr a.property⟩
    | (true,a) => ⟨s(a.val,f a),G.mem_edgeSet.mpr (adj a)⟩
  have sep (a b : G.neighborSet x) : s(x,a.val) ≠ s(b.val,f b) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨r,_⟩ | ⟨r,_⟩
    · exact (show G.Adj x b.val from b.property).ne r
    · exact nfx b r.symm
  have inj : Function.Injective e := by
    rintro ⟨(_|_),a⟩ ⟨(_|_),b⟩ eq <;> replace eq := congrArg Subtype.val eq
    · change s(x,a.val) = s(x,b.val) at eq
      refine Prod.ext rfl (Subtype.ext ?_)
      rcases Sym2.eq_iff.mp eq with ⟨_,r⟩ | ⟨r,s⟩
      · exact r
      · exact s.trans r
    · exact (sep a b eq).elim
    · exact (sep b a eq.symm).elim
    · change s(a.val,f a) = s(b.val,f b) at eq
      rcases Sym2.eq_iff.mp eq with ⟨r,_⟩ | ⟨r,s⟩
      · exact Prod.ext rfl (Subtype.ext r)
      have na : a.val ≠ z := fun t => no (t ▸ (show G.Adj x a.val from a.property))
      have nb : b.val ≠ z := fun t => no (t ▸ (show G.Adj x b.val from b.property))
      have am := (next a).resolve_left (fun t => nb (s.symm.trans t))
      have bm := (next b).resolve_left (fun t => na (r.trans t))
      exact (am.1 (r.symm ▸ bm.2)).elim
  have count := Fintype.card_le_of_injective e inj
  rw [Fintype.card_prod,Fintype.card_bool,G.card_neighborSet_eq_degree,← hx,hd,
    G.card_edgeSet] at count
  omega

end Xu
