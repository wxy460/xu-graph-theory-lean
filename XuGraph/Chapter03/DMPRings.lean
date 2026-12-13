import XuGraph.Chapter03.DMPRoutes

namespace Xu.DMP
open Set List
variable {a b x y z v : ℕ} {r s t l p h : Route} {e : Edge} {g B : Set Edge} {W : Set ℕ}

structure Ring (g : Set Edge) (r : Route) : Prop where
  long : 3 ≤ r.length
  simple : r.Nodup
  once : (border r).Nodup
  valid : rim r ⊆ g

theorem Ring.rotate (k : Ring g r) (d : r ~r s) : Ring g s :=
  ⟨d.perm.length_eq ▸ k.long,d.nodup_iff.mp k.simple,(border_rot d).nodup_iff.mp k.once,
    rim_rot d ▸ k.valid⟩

theorem Ring.rev (k : Ring g r) : Ring g r.reverse :=
  ⟨by simpa using k.long,List.nodup_reverse.mpr k.simple,(border_reverse _).nodup_iff.mpr k.once,
    by rw [rim_reverse];exact k.valid⟩

theorem arc_form (u : 2 ≤ p.length) : ∃ x l y, p = arc x l y := by
  match p with
  | [] => contradiction
  | x :: q =>
    have i : q ≠ [] := by rintro rfl;contradiction
    exact ⟨x,q.dropLast,q.getLast i,by rw [arc,List.dropLast_concat_getLast]⟩

theorem Ring.different (k : Ring g r) : r ≠ r.reverse := by
  obtain ⟨x,l,y,rfl⟩ := arc_form (le_trans (by decide) k.long)
  rw [arc.rev]
  intro d
  exact (List.nodup_cons.mp k.simple).1 (by simp [show x = y from (List.cons.inj d).1])

theorem arc_nodup : (arc x p y).Nodup ↔ x ≠ y ∧ x ∉ p ∧ y ∉ p ∧ p.Nodup := by
  simp [arc,List.nodup_append];grind

theorem round_nodup : (round x l y h).Nodup ↔
    (arc x l y).Nodup ∧ (arc y h x).Nodup ∧ List.Disjoint l h := by
  simp [round,List.nodup_append,arc_nodup,List.disjoint_iff_ne];grind

theorem links_start (x y : ℕ) (p : Route) : ∃ e ∈ links (arc x p y), Inc e x := by
  cases p with
  | nil => exact ⟨edge x y,List.mem_cons_self,by simp⟩
  | cons a p => exact ⟨edge x a,List.mem_cons_self,by simp⟩

theorem links_inner (m : v ∈ p) (x y : ℕ) : ∃ e ∈ links (arc x p y), Inc e v := by
  induction p generalizing x with
  | nil => contradiction
  | cons a p ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨edge x v,List.mem_cons_self,by simp⟩
    obtain ⟨e,u,i⟩ := ih m a
    exact ⟨e,List.mem_cons_of_mem _ u,i⟩

theorem links_at (m : v ∈ arc x p y) : ∃ e ∈ links (arc x p y), Inc e v := by
  rcases in_arc.mp m with rfl|m|rfl
  · exact links_start _ _ _
  · exact links_inner m _ _
  rw [← links_rev]
  exact links_start _ _ _

theorem links_unique (d : (arc x p y).Nodup) {f : Edge}
    (i : e ∈ links (arc x p y)) (j : f ∈ links (arc x p y))
    (u : Inc e x) (v : Inc f x) : e = f := by
  obtain ⟨a,t,k⟩ : ∃ a t, p ++ [y] = a :: t := by
    cases p <;> exact ⟨_,_,rfl⟩
  unfold arc at d i j
  rw [k] at d i j
  have q {e : Edge} (h : e ∈ links (x :: a :: t)) (o : Inc e x) : e = edge x a :=
    (List.mem_cons.mp (show e ∈ edge x a :: chain (a :: t) from h)).resolve_right
      (fun w => (List.nodup_cons.mp d).1 (chain_in (e := e) (p := a :: t) w o))
  exact (q i u).trans (q j v).symm

theorem round_once : (border (round x l y h)).Nodup ↔
    (chain (arc x l y)).Nodup ∧ (chain (arc y h x)).Nodup ∧
      Disjoint (links (arc x l y)) (links (arc y h x)) := by
  rw [border_round,List.nodup_append,Set.disjoint_left]
  simp only [links,Set.mem_setOf_eq];grind

theorem make_ring (u : (round x l y h).Nodup)
    (d : Disjoint (links (arc x l y)) (links (arc y h x))) (i : links (arc x l y) ⊆ g)
    (j : links (arc y h x) ⊆ g) : Ring g (round x l y h) := by
  obtain ⟨a,b,_⟩ := round_nodup.mp u
  refine ⟨?_,u,round_once.mpr ⟨chain_nodup a,chain_nodup b,d⟩,?_⟩
  · by_contra! m
    simp [round] at m
    have l0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    have h0 : h = [] := List.length_eq_zero_iff.mp (by omega)
    subst l h
    exact Set.disjoint_left.mp d (show edge x y ∈ links (arc x [] y) from List.mem_cons_self)
      (by rw [edge_symm];exact List.mem_cons_self)
  rw [rim_round];exact union_subset i j

structure Ear (W : Set ℕ) (B : Set Edge) (x : ℕ) (p : Route) (y : ℕ) : Prop where
  start : x ∈ W
  stop : y ∈ W
  simple : (arc x p y).Nodup
  inner : ∀ v ∈ p, v ∉ W
  way : links (arc x p y) ⊆ B

theorem Ear.ne (d : Ear W B x p y) : x ≠ y := (arc_nodup.mp d.simple).1

theorem Ear.inside (d : Ear W B x p y) : W ∩ nodes (arc x p y) = {x,y} := by
  ext v
  simp only [mem_inter_iff,mem_nodes,in_arc,Set.mem_insert_iff,mem_singleton_iff]
  have := d.start
  have := d.stop
  have := d.inner v
  grind

theorem Ear.rings (k : Ring g (round x l y h)) (d : Ear W B x p y)
    (v : nodes (round x l y h) ⊆ W) (i : B ⊆ g) (o : Disjoint (rim (round x l y h)) B) :
    Ring g (round x l y p.reverse) ∧ Ring g (round x p y h) := by
  obtain ⟨a,b,_⟩ := round_nodup.mp k.simple
  have f := k.valid
  rw [rim_round] at o f
  have m : (arc y p.reverse x).Nodup := by rw [← arc.rev];exact List.nodup_reverse.mpr d.simple
  constructor
  · apply make_ring (round_nodup.mpr ⟨a,m,fun z u w =>
      d.inner z (List.mem_reverse.mp w) (v (in_round.mpr (.inl (.inr u))))⟩)
    · rw [links_rev];exact o.mono subset_union_left d.way
    · exact subset_union_left.trans f
    rw [links_rev];exact d.way.trans i
  apply make_ring (round_nodup.mpr ⟨d.simple,b,fun z u w =>
    d.inner z u (v (in_round.mpr (.inr (.inr w))))⟩)
  · exact o.symm.mono d.way subset_union_right
  · exact d.way.trans i
  exact subset_union_right.trans f

end Xu.DMP
