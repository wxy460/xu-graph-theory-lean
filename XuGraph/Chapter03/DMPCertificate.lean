import XuGraph.Chapter03.DMPBoundaries

namespace Xu.DMP
open Set
variable {s t : Stage} {g : Set Edge} {r p : Route} {e : Edge} {n : ℕ} {L : List Edge}

theorem finite_list {α : Type*} (u : List α) : {i | i ∈ u}.Finite := by
  classical
  exact (u.toFinset.finite_toSet).subset (fun _ i => List.mem_toFinset.mpr i)

theorem card_list {α : Type*} {u : List α} (n : u.Nodup) : {i | i ∈ u}.ncard = u.length := by
  classical
  rw [show {i | i ∈ u} = ↑u.toFinset from by ext;simp,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup n]

theorem chain_length (x y : ℕ) (p : Route) : (chain (arc x p y)).length = p.length + 1 := by
  simp [chain,arc]

theorem border_length (r : Route) : (border r).length = r.length := by
  cases r with
  | nil => rfl
  | cons x l => exact chain_length x x l

structure Certificate (g : Set Edge) (s : Stage) : Prop where
  valid : Valid g s
  nonempty : s.pool.Nonempty
  twice : ∀ e ∈ g, e ∉ s.rest → Twin s e
  linked : Linked s
  balance : s.used.ncard + s.faces.length + s.rest.ncard = g.ncard + 2

theorem first_cert (a : Ring (graphSet L) r) : Certificate (graphSet L) (firstStage L r) := by
  refine ⟨start_valid a,⟨r,List.mem_cons_self⟩,?_,?_,?_⟩
  · intro e m t
    rw [first_rest] at t
    have v : e ∈ rim r := by_contra fun k => t ⟨m,k⟩
    refine ⟨r,r.reverse,a.different,fun b => ?_⟩
    rw [On,first_pool]
    exact ⟨fun i => i.1,by
      rintro (rfl|rfl)
      · exact ⟨.inl rfl,v⟩
      exact ⟨.inr rfl,by rw [rim_reverse];exact v⟩⟩
  · intro P v
    obtain ⟨e,m⟩ : ∃ e, e ∈ border r := by
      have k := border_length r
      have := a.long
      exact List.exists_mem_of_length_pos (by omega)
    have k (r1) (i : r1 ∈ (firstStage L r).pool) : On (firstStage L r) e r1 := by
      refine ⟨i,?_⟩
      rw [first_pool] at i
      rcases i with rfl|rfl
      · exact m
      rw [rim_reverse];exact m
    exact fun r x t y => v e r t (k r x) (k t y)
  rw [first_used,first_rest]
  have d := Set.ncard_diff_add_ncard_of_subset a.valid (finite_list _)
  have v : (rim r).ncard = r.length := (card_list a.once).trans (border_length _)
  have k : (nodes r).ncard = r.length := card_list a.simple
  have b : (firstStage L r).faces.length = 2 := rfl
  omega

theorem Insertion.certificate (d : Insertion s p n) (a : Certificate g s) :
    Certificate g (s.insert p n) := by
  refine ⟨d.keeps_valid a.valid,⟨d.first,by rw [d.after];exact .inl rfl⟩,
    d.twins a.valid a.twice,d.linked a.valid a.linked,?_⟩
  have b := a.balance
  have c := Set.ncard_diff_add_ncard_of_subset d.subset (finite_list s.left)
  have z := Set.ncard_union_add_ncard_inter s.used (nodes (arc d.x d.q d.y))
    (finite_list _) (finite_list _)
  have k : (nodes (arc d.x d.q d.y)).ncard = d.q.length + 2 := by
    change {x | x ∈ arc d.x d.q d.y}.ncard = _
    rw [card_list d.ear.simple];simp [arc]
  have j : (links (arc d.x d.q d.y)).ncard = d.q.length + 1 :=
    (card_list (chain_nodup d.ear.simple)).trans (chain_length _ _ _)
  rw [d.vertices a.valid,d.remaining,d.next_faces,List.length_cons,List.length_cons]
  rw [d.ear.inside,Set.ncard_pair d.ear.ne,k] at z
  have h := d.perm.length_eq
  rw [List.length_cons] at h
  omega

theorem run_certificate {q : List Move} (a : start L r = some s) (b : s.run q = some t) :
    Certificate (graphSet L) t := by
  obtain ⟨rfl,h,_⟩ := start_facts a
  exact run_induction _ b (first_cert h) (fun _ _ _ d c => d.certificate c)

end Xu.DMP
