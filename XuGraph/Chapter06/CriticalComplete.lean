import XuGraph.Chapter06.CriticalSeparator

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {S : Set V}

theorem Paintable.extra (p : G.Paintable k S) (m : G.IndepOn Sᶜ) :
    G.Colorable (k+1) := by
  obtain ⟨f,g⟩ := p
  refine ⟨fun x => if x ∈ S then (f x).castSucc else Fin.last k,?_⟩
  intro x y e
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> simp only [if_pos,if_neg,a,b,not_false_eq_true]
  · exact fun q => g x a y b e (Fin.castSucc_injective _ q)
  · exact Fin.castSucc_ne_last _
  · exact (Fin.castSucc_ne_last _).symm
  exact (m x a y b e).elim

theorem Critical.two_vertices (h : G.Critical 2) : G.Complete ∧ ∃ x y : V, x ≠ y ∧ {x,y} = univ := by
  obtain ⟨e⟩ := h.nonempty
  obtain ⟨⟨x,y⟩,q⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at q
  have a : G.Adj x y := ⟨e,q.symm⟩
  have d := Loopless.ne (G := G) h.simple.1 a
  obtain ⟨f,p⟩ := h.omit e
  have u (v : V) : v = x ∨ v = y := by
    obtain ⟨i,m⟩ := h.incident v
    obtain rfl : i = e := by
      by_contra t
      exact p _ t _ _ (G.ends i).out_eq.symm (show f _ = f _ from @Subsingleton.elim (Fin 1) inferInstance _ _)
    rwa [Inc,← q,Sym2.mem_iff] at m
  refine ⟨⟨h.simple,?_⟩,x,y,d,eq_univ_of_forall u⟩
  intro v w n
  rcases u v with rfl|rfl <;> rcases u w with rfl|rfl
  · exact (n rfl).elim
  · exact a
  · exact G.adj_symm a
  exact (n rfl).elim

variable [Fintype V]

theorem HasChromaticNumber.order_le (h : G.HasChromaticNumber k) : k ≤ G.order :=
  h.2 (Colorable.loopless h.1).order_colorable

theorem Complete.critical (h : G.Complete) (n : 2 ≤ G.order) : G.Critical G.order := by
  have l : G.Loopless := h.1.1
  refine ⟨n,(chi_order h.1).mpr h,?_⟩
  intro H r
  have m := l.restrict H
  apply m.chi_le.mp
  apply Nat.le_sub_one_of_lt
  have t : (G.restrict H).order ≤ G.order := Fintype.card_le_of_injective _ Subtype.val_injective
  apply lt_of_le_of_ne (m.chi_spec.order_le.trans t)
  intro eq
  have a : (G.restrict H).order = G.order := t.antisymm (eq.symm.trans_le m.chi_spec.order_le)
  have all : H.verts = univ := by
    refine eq_univ_of_forall fun v => ?_
    by_contra i
    exact (Fintype.card_subtype_lt (p := fun x => x ∈ H.verts) i).ne a
  have hh : (G.restrict H).Complete := by
    apply (chi_order (restrict_simple h.1 H)).mp
    rw [a,← eq]
    exact m.chi_spec
  apply r.resolve_left (not_not.mpr all)
  apply eq_univ_of_forall
  intro e
  obtain ⟨⟨x,y⟩,q⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at q
  let f (v : V) : H.verts := ⟨v,by rw [all];trivial⟩
  have d : x ≠ y := l.ne ⟨e,q.symm⟩
  obtain ⟨i,t⟩ := hh.2 (f x) (f y) (fun w => d (congrArg Subtype.val w))
  have a : i.val = e := h.1.2 (((G.restrict_endpoints H _ _ _).mp t).trans q)
  exact a ▸ i.property

theorem critical_two : G.Critical 2 ↔ G.Complete ∧ G.order = 2 := by
  refine ⟨fun h => ⟨h.two_vertices.1,?_⟩,fun ⟨a,b⟩ => b ▸ a.critical (le_of_eq b.symm)⟩
  obtain ⟨x,y,d,u⟩ := h.two_vertices.2
  have j := ncard_pair d
  rwa [u,ncard_univ,Nat.card_eq_fintype_card] at j

omit [Fintype V] in
theorem Critical.separation (h : G.Critical k) (m : G.IndepOn S)
    (d : ∃ x ∈ S, ∃ y ∈ S, x ≠ y) : ¬G.reduced.IsClique Sᶜ := by
  intro a
  have j := h.no_clique_cut a
  rw [compl_compl] at j
  obtain ⟨x,i,y,t,e⟩ := d
  exact e (j (fun w => x = w) (fun _ u _ v g => (m _ u _ v g).elim) x i y t rfl)

theorem Critical.order_ne (h : G.Critical k) : G.order ≠ k+1 := by
  intro a
  have b : ¬G.Complete := by
    intro e
    have u := ((chi_order h.simple).mpr e).2 h.value.1
    omega
  have u : ¬∀ x y, x ≠ y → G.Adj x y := fun t => b ⟨h.simple,t⟩
  push Not at u
  obtain ⟨x,y,d,t⟩ := u
  let A : Set V := {x,y}
  have l : G.Loopless := h.simple.1
  have i : G.IndepOn A := by
    rintro _ (rfl|rfl) _ (rfl|rfl) e
    · exact l.ne e rfl
    · exact t e
    · exact t (G.adj_symm e)
    exact l.ne e rfl
  have bound := h.two
  have c : (Aᶜ : Set V).ncard = k-1 := by
    rw [ncard_compl,Nat.card_eq_fintype_card,show A.ncard = 2 from ncard_pair d]
    change G.order - 2 = _
    omega
  have j : (Aᶜ : Set V).Nonempty := (ncard_pos (toFinite _)).mp (by omega)
  let H := Subgraph.induced G.Inc Aᶜ j
  have m := (l.restrict H).chi_spec
  have q : (G.restrict H).order = k-1 := by
    rw [order,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact c
  have z : G.Paintable (G.restrict H).chi Aᶜ := (paintable_iff j).mpr m.1
  have low := h.value.2 (z.extra (by rwa [compl_compl]))
  have upper := m.order_le
  have eq : (G.restrict H).chi = (G.restrict H).order := by omega
  rw [eq] at m
  have full := (chi_order (restrict_simple h.simple H)).mp m
  apply h.separation i ⟨x,.inl rfl,y,.inr rfl,d⟩
  intro v r w f e
  exact ⟨e,G.restrict_adj H ⟨v,r⟩ ⟨w,f⟩ (full.2 _ _ (fun b => e (congrArg Subtype.val b)))⟩

end Xu.UGraph
