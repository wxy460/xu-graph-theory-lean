import XuGraph.Chapter04.TileLines

namespace Xu.Tiling.Squared.Wiring
open Finset
noncomputable section
variable {E V : Type*} [Fintype E] {R : Squared E} (L : R.Wiring V) [DecidableEq V]

def sign (v : V) (e : Option E) : ℝ :=
  (if L.label (e,false) = v then 1 else 0) - (if L.label (e,true) = v then 1 else 0)

theorem select_line (x : ℝ) (v : V) :
    ∃ c : ℝ, ∀ p : Port E, R.bandX p.1 x ≠ 0 →
      (if L.label p = v then (1 : ℝ) else 0) =
        c * (if R.ordinate p = L.y v then 1 else 0) := by
  by_cases h : ∃ q : Port E, R.bandX q.1 x ≠ 0 ∧ L.label q = v
  · obtain ⟨q,a,rfl⟩ := h
    refine ⟨1,fun p b => ?_⟩
    rw [one_mul,L.ordinate q]
    have equiv : L.label p = L.label q ↔ R.ordinate p = R.ordinate q := by
      constructor
      · intro e
        rw [← L.ordinate,← L.ordinate,e]
      intro e
      have u := R.at_X a
      have w := R.at_X b
      exact L.agree _ _ ⟨e,w.1.trans u.2.le,u.1.trans w.2.le⟩
    simp only [equiv]
  refine ⟨0,fun p b => ?_⟩
  rw [zero_mul,if_neg (fun eq => h ⟨p,b,eq⟩)]

theorem vertical_balance (v : V) (x : ℝ) :
    ∑ i, L.sign v (some i) * R.bandX (some i) x = L.sign v none * R.bandX none x := by
  obtain ⟨c,h⟩ := L.select_line x v
  have s (e : Option E) :
      L.sign v e * R.bandX e x =
      c * (R.bandX e x * jump (R.ordinate (e,false)) (R.ordinate (e,true)) (L.y v)) := by
    by_cases z : R.bandX e x = 0
    · simp [z]
    rw [sign,h (e,false) z,h (e,true) z,jump]
    ring
  simp_rw [s]
  rw [← mul_sum,R.all_at_X]

theorem balances (v : V) : ∑ e, L.sign v (some e) * R.current e = L.sign v none * R.width := by
  have h := integrate_bands (w := fun i => L.sign v (some i)) (S := univ)
    (l := fun i => (R.tile i).left) (r := fun i => (R.tile i).right)
    (a := 0) (b := R.width) (c := L.sign v none) (L.vertical_balance v) id
  simpa only [id_eq,Tile.right,add_sub_cancel_left,sub_zero,current] using h

theorem net (v : V) : L.graph.divergence R.current v =
    (if L.source = v then R.width else 0) - (if L.sink = v then R.width else 0) := by
  simpa only [DGraph.divergence,graph,DGraph.head,DGraph.tail,source,sink,sign,sub_mul,ite_mul,
    one_mul,zero_mul] using L.balances v

theorem outflow : L.graph.divergence R.current L.source = R.width := by
  simp [L.net,L.distinct.symm]

theorem inflow : L.graph.divergence R.current L.sink = -R.width := by simp [L.net,L.distinct]

theorem internal {v : V} (a : v ≠ L.source) (b : v ≠ L.sink) :
    L.graph.divergence R.current v = 0 := by simp [L.net,a.symm,b.symm]

omit [DecidableEq V] in
theorem incident (v : V) : v = L.source ∨ v = L.sink ∨ ∃ i, L.graph.Inc i v := by
  obtain ⟨⟨_|e,_|_⟩,rfl⟩ := L.onto v
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨e,.inl rfl⟩)
  exact .inr (.inr ⟨e,.inr rfl⟩)

theorem incoming {v : V} (a : v ≠ L.source) : ∃ i, L.graph.head i = v := by
  by_contra! h
  have eq : L.graph.divergence R.current v =
      ∑ i, if L.graph.tail i = v then R.current i else 0 := by
    simp [DGraph.divergence,h]
  have nn (i : E) (_ : i ∈ univ) : 0 ≤ if L.graph.tail i = v then R.current i else 0 :=
    ite_nonneg (R.side_pos _).le le_rfl
  by_cases b : v = L.sink
  · subst v
    rw [L.inflow] at eq
    exact (neg_neg_of_pos R.tiling.wide).not_ge (eq.symm ▸ sum_nonneg nn)
  obtain ⟨i,f⟩ := ((L.incident v).resolve_left a).resolve_left b
  have t := f.resolve_right (h i)
  rw [L.internal a b] at eq
  exact (sum_pos' nn ⟨i,mem_univ _,by rw [if_pos t];exact R.side_pos i⟩).ne eq

theorem outgoing {v : V} (a : v ≠ L.sink) : ∃ i, L.graph.tail i = v := by
  by_contra! h
  have eq : L.graph.divergence R.current v =
      -(∑ i, if L.graph.head i = v then R.current i else 0) := by
    simp [DGraph.divergence,h]
  have nn (i : E) (_ : i ∈ univ) : 0 ≤ if L.graph.head i = v then R.current i else 0 :=
    ite_nonneg (R.side_pos _).le le_rfl
  by_cases b : v = L.source
  · subst v
    rw [L.outflow] at eq
    exact R.tiling.wide.not_ge (eq.trans_le (neg_nonpos.mpr (sum_nonneg nn)))
  obtain ⟨i,t⟩ := L.incoming b
  rw [L.internal b a,eq_comm,neg_eq_zero] at eq
  exact (sum_pos' nn ⟨i,mem_univ _,by rw [if_pos t];exact R.side_pos i⟩).ne' eq

variable [Fintype V]

theorem from_source (v : V) : L.graph.Reaches L.source v := by
  classical
  apply (L.graph.reach_iff_cut _ _).mpr
  intro S a b
  obtain ⟨w,m,f⟩ := exists_min_image (univ.filter (· ∉ S)) L.y
    ⟨v,mem_filter.mpr ⟨mem_univ _,b⟩⟩
  have h := (mem_filter.mp m).2
  obtain ⟨i,g⟩ := L.incoming (v := w) (by rintro rfl;exact h a)
  refine ⟨i,?_,g.symm ▸ h⟩
  by_contra e
  exact (L.increasing i).not_ge (by rw [g];exact f _ (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem to_sink (v : V) : L.graph.Reaches v L.sink := by
  classical
  apply (L.graph.reach_iff_cut _ _).mpr
  intro S a b
  obtain ⟨w,m,f⟩ := exists_max_image (univ.filter (· ∈ S)) L.y
    ⟨v,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  have h := (mem_filter.mp m).2
  obtain ⟨i,g⟩ := L.outgoing (v := w) (by rintro rfl;exact b h)
  refine ⟨i,g.symm ▸ h,fun e => ?_⟩
  exact (L.increasing i).not_ge (by rw [g];exact f _ (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem connected : L.graph.Connected := by
  have s (v : V) : Relation.ReflTransGen L.graph.Adj L.source v := by
    have k := L.from_source v
    induction k with
    | refl => exact .refl
    | tail _ a t => exact .tail t (.inl a)
  intro v w
  exact (Relation.ReflTransGen.symmetric (r := L.graph.Adj) (fun _ _ h => Or.symm h) (s v)).trans (s w)

def network : CapacityNetwork V E where
  graph := L.graph
  connected := L.connected
  source := L.source
  sink := L.sink
  distinct := L.distinct
  weight := fun _ => R.width
  nonneg _ := R.tiling.wide.le

theorem flow : L.network.Flow R.current := by
  refine ⟨fun e => ⟨(R.side_pos _).le,?_⟩, fun _ a b => L.internal a b⟩
  obtain ⟨_,a,b,_⟩ := R.tiling.fits e (mem_univ _)
  exact le_trans (le_add_of_nonneg_left a) b

theorem value : L.network.value R.current = R.width := L.outflow

theorem cut_flow : R.current ∈ L.graph.cutSpace ∧ L.network.Flow R.current ∧
    L.network.value R.current = R.width :=
  ⟨L.graph.mem_cutSpace.mpr L.cutVector,L.flow,L.value⟩

end
end Xu.Tiling.Squared.Wiring
