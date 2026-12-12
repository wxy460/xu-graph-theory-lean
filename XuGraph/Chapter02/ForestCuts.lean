import XuGraph.Chapter02.Trees

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E) {x y z : V} {e : E}

theorem sides {S : Set V} (a : G.ends e = s(x,y)) :
    e ∈ G.cut S ↔ ¬(x ∈ S ↔ y ∈ S) := by
  constructor
  · rintro ⟨u,hu,v,hv,r⟩ h
    rcases Sym2.eq_iff.mp (a.symm.trans r) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hv (h.mp hu)
    exact hv (h.mpr hu)
  intro ne
  by_cases hx : x ∈ S
  · exact ⟨x,hx,y,fun hy => ne (iff_of_true hx hy),a⟩
  have hy : y ∈ S := Classical.byContradiction (fun n => ne (iff_of_false hx n))
  exact ⟨y,hy,x,hx,a.trans (Sym2.eq_swap ..)⟩

theorem walk_same_side (p : G.Walk x y) {S : Set V}
    (h : ∀ e ∈ p.edges, e ∉ G.cut S) : x ∈ S ↔ y ∈ S := by
  induction p with
  | nil => rfl
  | cons a b q ih =>
    have m := not_not.mp (mt (G.sides (S := S) b).mpr (h a List.mem_cons_self))
    exact m.trans (ih (fun _ t => h _ (List.mem_cons_of_mem _ t)))

def Essential (e : E) := ∃ S : Set V, G.cut S = {e}

theorem essential_iff (a : G.ends e = s(x,y)) :
    G.Essential e ↔ ∀ p : G.Walk x y, e ∈ p.edges := by
  constructor
  · rintro ⟨S,eq⟩ p
    by_contra miss
    have m := G.walk_same_side p (S := S) fun b mb h => by
      have f : b = e := Set.mem_singleton_iff.mp (show b ∈ ({e} : Set E) from eq ▸ h)
      exact miss (f ▸ mb)
    exact (G.sides a).mp (show e ∈ G.cut S by rw [eq];exact rfl) m
  intro must
  let S := {v | ∃ p : G.Walk x v, e ∉ p.edges}
  have hx : x ∈ S := ⟨.nil _,List.not_mem_nil⟩
  have hy : y ∉ S := fun ⟨q,n⟩ => n (must q)
  refine ⟨S,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_,hx,_,hy,a⟩)⟩
  rintro b ⟨u,⟨p,n⟩,v,nv,r⟩
  change b = e
  by_contra ne
  apply nv
  exact ⟨p.snoc b r,by simp [Chain.snoc,Chain.append_edges,Chain.edges,n,Ne.symm ne]⟩

theorem forest_iff_essential : G.Forest ↔ ∀ e, G.Essential e := by
  constructor
  · intro h e
    obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = G.ends e at a
    apply (G.essential_iff a.symm).mpr
    intro p
    by_contra miss
    obtain ⟨q,nd,_,sub⟩ := p.erase_repetitions
    have t := (q.simple_path (ends := G.ends) (fun _ _ _ r => r) nd).1
    let c : G.Walk y y := .cons e (a.symm.trans (Sym2.eq_swap ..)) q
    have cyc : c.IsCycle :=
      ⟨Nat.succ_pos _,nd,List.nodup_cons.mpr ⟨fun m => miss (sub.subset m),t⟩⟩
    exact h ⟨_,_,c,cyc,rfl⟩
  rintro all ⟨_,x,p,c,rfl⟩
  cases p with
  | nil => exact Nat.lt_irrefl 0 c.1
  | cons a ha p =>
    have m := (G.essential_iff (ha.trans (Sym2.eq_swap ..))).mp (all _) p
    exact (List.nodup_cons.mp c.2.2).1 m

theorem forest_simple (h : G.Forest) : G.Simple := by
  have every := G.forest_iff_essential.mp h
  constructor
  · intro e loop
    obtain ⟨⟨u,v⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    change s(u,v) = G.ends e at a
    rw [Loop,← a] at loop
    obtain rfl : u = v := loop
    exact List.not_mem_nil ((G.essential_iff a.symm).mp (every _) (.nil _))
  intro e f eq
  obtain ⟨⟨u,v⟩,a⟩ := Sym2.mk_surjective (G.ends f)
  change s(u,v) = G.ends f at a
  exact List.mem_singleton.mp ((G.essential_iff (eq.trans a.symm)).mp (every _)
    (.cons f a.symm (.nil _)))

theorem forest_trail (h : G.Forest) (p : G.Walk x y) (t : p.Trail) : p.Simple := by
  induction p with
  | nil => exact List.nodup_singleton _
  | @cons u v w a r q ih =>
    obtain ⟨out,trail⟩ := List.nodup_cons.mp t
    refine List.nodup_cons.mpr ⟨fun m => ?_,ih trail⟩
    obtain ⟨l,_,_,_,e⟩ := q.split_at (show u ∈ q.vertices from m)
    have used := (G.essential_iff (r.trans (Sym2.eq_swap ..))).mp
      (G.forest_iff_essential.mp h a) l
    exact out (by rw [e];exact List.mem_append_left _ used)

theorem forest_unique (h : G.Forest) (p q : G.Walk x y) (t : p.Trail) (u : q.Trail) :
    p = q := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons e a r =>
      exact ((List.nodup_cons.mp (G.forest_trail h (.cons e a r) u)).1 r.end_mem).elim
  | @cons a b c e he p ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp t
    let rev := p.reverse (fun _ _ _ r => r.trans (Sym2.eq_swap ..))
    have m := (G.essential_iff he).mp (G.forest_iff_essential.mp h e) (q.append rev)
    rw [Chain.append_edges,List.mem_append] at m
    have mq : e ∈ q.edges := m.resolve_right (by simpa [rev,Chain.reverse_edges] using out)
    cases q with
    | nil => exact (List.not_mem_nil mq).elim
    | @cons _ d _ f hf q =>
      have absent := (List.nodup_cons.mp (G.forest_trail h (.cons f hf q) u)).1
      rcases List.mem_cons.mp mq with rfl|me
      · have same : b = d := by
          rcases Sym2.eq_iff.mp (he.symm.trans hf) with r|⟨l,r⟩
          · exact r.2
          exact r.trans l
        subst d
        rw [ih q nd (List.nodup_cons.mp u).2]
      exact (absent (q.vertex_of_edge (ends := G.ends) (fun _ _ _ r => r) me
        (by rw [he,Sym2.mem_iff];exact .inl rfl))).elim

theorem tree_unique_path : G.Tree ↔ (∀ e, ¬G.Loop e) ∧
    ∀ x y, x ≠ y → ∃! p : G.Walk x y, p.Path := by
  constructor
  · rintro ⟨conn,h⟩
    refine ⟨(G.forest_simple h).1,fun x y _ => ?_⟩
    obtain ⟨p,hp⟩ := (G.path_iff_reach _ _).mpr (conn x y)
    exact ⟨p,hp,fun q hq => G.forest_unique h q p hq.1 hp.1⟩
  rintro ⟨no,unique⟩
  constructor
  · intro x y
    by_cases eq : x = y
    · subst y;exact .refl
    exact (G.path_iff_reach _ _).mp (unique x y eq).exists
  rintro ⟨_,x,p,c,rfl⟩
  cases p with
  | nil => exact Nat.lt_irrefl 0 c.1
  | @cons _ y _ e a q =>
    have ne : y ≠ x := by
      rintro rfl
      exact no e (by rw [Loop,a];rfl)
    have hp := q.simple_path (ends := G.ends) (fun _ _ _ r => r) c.2.1
    let p : G.Walk y x := .cons e (a.trans (Sym2.eq_swap ..)) (.nil _)
    have pp : p.Path := ⟨List.nodup_singleton _,List.nodup_nil⟩
    have same : p = q := (unique _ _ ne).unique pp hp
    exact (List.nodup_cons.mp c.2.2).1 (same ▸ (show e ∈ p.edges from List.mem_cons_self))

end Xu.UGraph
