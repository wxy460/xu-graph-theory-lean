import XuGraph.Chapter05.AlternatingComponents

namespace Xu.Alternation
open Set
open scoped symmDiff
variable {V E : Type*} {G : UGraph V E} {M N D T : Set E} {x y v : V}
  {p : G.Walk x y} {e f : E}

theorem Whole.join (h : Whole G D p) (i : e ∈ p.edges) (u : G.Inc e v)
    (k : f ∈ D) (j : G.Inc f v) : f ∈ p.edges :=
  h.2.2 v (p.vertex_of_edge (ends := G.ends) (fun _ _ _ g => g) i u) f k j

theorem Whole.enlarge {a b : V} {q : G.Walk a b} (h : Whole G D p)
    (r : Whole G (D \ p.edgeSupport) q) (w : q.edges ≠ []) : Whole G D q := by
  refine ⟨r.1,fun _ j => (r.2.1 j).1,?_⟩
  intro z m f i u
  refine r.2.2 _ m _ ⟨i,?_⟩ u
  intro j
  have d : ∃ e ∈ q.edges, G.Inc e z := by
    obtain ⟨left,right,eq⟩ := q.split_at m
    rw [eq.2.2] at w ⊢
    cases right with
    | cons a h _ =>
      exact ⟨a,List.mem_append_right _ List.mem_cons_self,by rw [UGraph.Inc,h];exact Sym2.mem_mk_left _ _⟩
    | nil =>
      have s : ∀ ⦃e u v⦄, G.step e u v → G.step e v u :=
        fun _ _ _ t => t.trans Sym2.eq_swap
      rw [Chain.edges,List.append_nil] at w
      have a := left.reverse_edges s
      generalize left.reverse s = l at a
      cases l with
      | nil =>
        rw [Chain.edges,eq_comm,List.reverse_eq_nil_iff] at a
        exact (w a).elim
      | cons e k r =>
        have i : e ∈ left.edges.reverse := a ▸ (show e ∈ (Chain.cons e k r).edges from List.mem_cons_self)
        exact ⟨e,List.mem_append_left _ (List.mem_reverse.mp i),
          by rw [UGraph.Inc,k];exact Sym2.mem_mk_left _ _⟩
  obtain ⟨e,o,b⟩ := d
  exact (r.2.1 o).2 (h.join j u (r.2.1 o).1 b)

variable [Finite E]

theorem mass_remove (h : T ⊆ D) (w : E → ℤ) : mass (D \ T) w + mass T w = mass D w := by
  classical
  letI := Fintype.ofFinite E
  simp only [mass_univ,← Finset.sum_add_distrib,mem_diff]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases k : e ∈ T
  · simp [k,h k]
  simp [k]

theorem positive_component (m : G.FreeEdges M) (n : G.FreeEdges N)
    (l : G.Loopless) (w : E → ℤ) (sub : D ⊆ M ∆ N) (pos : 0 < mass D w) :
    ∃ x y, ∃ p : G.Walk x y, Whole G D p ∧ 0 < mass p.edgeSupport w := by
  classical
  induction D using (measure (fun D : Set E => D.ncard)).wf.induction with
  | _ D ih =>
    have v : D.Nonempty := by
      by_contra! t
      simp [t,mass] at pos
    obtain ⟨e,u⟩ := v
    obtain ⟨x,y,p,i,h⟩ := (thin_diff m n sub).through l (G.endpoint e false)
    have j : e ∈ p.edgeSupport := h.2.2 _ i _ u (G.endpoint_mem _ _)
    by_cases t : 0 < mass p.edgeSupport w
    · exact ⟨_,_,p,h,t⟩
    have a : D \ p.edgeSupport ⊂ D :=
      ⟨diff_subset,fun q => (q u).2 j⟩
    have r := mass_remove h.2.1 w
    obtain ⟨b,c,q,k,g⟩ := ih _ (ncard_lt_ncard a) (a.1.trans sub) (by omega)
    refine ⟨b,c,q,h.enlarge k ?_,g⟩
    intro eq
    rw [mass_trail k.1,eq] at g
    simp at g

end Xu.Alternation
