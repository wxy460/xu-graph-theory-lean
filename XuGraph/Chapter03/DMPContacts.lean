import XuGraph.Chapter03.DMPPositive
import XuGraph.Chapter03.DMPSearch

namespace Xu.DMP
open Set UGraph
variable {m n : ℕ} {E : Fin m → Fin n × Fin n} {s : Stage} {b : Branch} {x : ℕ}
  {p : Route} {W : Set ℕ} {B : Set Edge} {L : List Edge}

theorem used_bound (w : Valid (net E) s) (h : x ∈ s.used) : x < n := by
  obtain ⟨r,m,j⟩ := List.mem_flatten.mp h
  obtain ⟨e,a,k⟩ := (w.rings _ m).vertex j
  exact tag_bound ((w.rings _ m).valid a) k

theorem Certificate.used_other (a : Certificate (net E) s) (x : Fin n) :
    ∃ y : Fin n, y ≠ x ∧ y.val ∈ s.used := by
  obtain ⟨r,m⟩ := a.nonempty
  have k := a.valid.rings _ m
  obtain ⟨u,p,v,rfl⟩ := arc_form (le_trans (by decide) k.long)
  have d := (arc_nodup.mp k.simple).1
  have z : ∃ t ∈ s.used, t ≠ x.val := by
    by_cases l : u = x.val
    · exact ⟨v,Stage.in_used m (by simp),by grind⟩
    exact ⟨u,Stage.in_used m (by simp),l⟩
  obtain ⟨t,h,r⟩ := z
  exact ⟨⟨t,used_bound a.valid h⟩,fun eq => r (congrArg Fin.val eq),h⟩

theorem Certificate.must_use (a : Certificate (net E) s) {e : Edge}
    (m : e ∈ net E) (i : Inc e x) (k : x ∉ s.used) : e ∈ s.rest := by
  by_contra v
  obtain ⟨r,t,_,d⟩ := a.twice _ m v
  have q := (d r).mpr (.inl rfl)
  exact k (Stage.in_used q.1 (rim_in q.2 i))

theorem other_pin [Nonempty (Fin n)] (a : Certificate (net E) s)
    (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ)
    (q : s.Pieces) (x : Fin n) : ∃ y ∈ pins q, y ≠ x.val := by
  by_contra! t
  let P (v : Fin n) := touches q.val v.val
  have absent (v : Fin n) (j : v ≠ x) (b : P v) : v.val ∉ s.used :=
    fun m => j (Fin.ext (t _ ⟨m,b⟩))
  have step {v u : Fin n} (j : v ≠ x) (i : (Grid.graph E).Adj v u) (b : P v) : P u := by
    obtain ⟨e,d⟩ := i
    have g := tag_mem E e
    have s1 : Inc (tag E e) v.val := tag_inc.mpr (by simp [UGraph.Inc,d])
    have s2 : Inc (tag E e) u.val := tag_inc.mpr (by simp [UGraph.Inc,d])
    have h := absent v j b
    obtain ⟨f,r,z⟩ := b
    exact ⟨_,q.property.grow r (a.must_use g s1 h) ⟨_,h,z,s1⟩,s2⟩
  have u : (Grid.graph E).StableOn (univ \ {x}) P := fun _ v _ r i =>
    ⟨step v.2 i,step r.2 ((Grid.graph E).adj_symm i)⟩
  obtain ⟨e,i⟩ := q.property.exists_edge
  obtain ⟨j,rfl⟩ := mem_net.mp (a.valid.outside (q.property.sub i))
  have l : (E j).1 ≠ (E j).2 := fun d =>
    w.1 j (by simp [Loop,Grid.graph,d])
  obtain ⟨v,h,c⟩ : ∃ v : Fin n, v ≠ x ∧ P v := by
    by_cases z : (E j).1 = x
    · exact ⟨(E j).2,by grind,tag E j,i,by simp [tag]⟩
    exact ⟨_,z,tag E j,i,by simp [tag]⟩
  obtain ⟨y,m,b⟩ := a.used_other x
  exact absent y m (k.2.2 x P u v ⟨trivial,h⟩ y ⟨trivial,m⟩ c) b

theorem ordered_edges (o : ∀ e ∈ L, e.1 ≤ e.2) : graphSet L = eds L := by
  have k : L.map normal = L := List.map_congr_left (g := id) (fun e m => by
    simp [normal,edge,min_eq_left (o _ m),max_eq_right (o _ m)]) |>.trans (List.map_id _)
  rw [graphSet,k]

theorem front_of_tips (c : Coherent W (eds L)) (o : ∀ e ∈ L, e.1 ≤ e.2)
    (m : touches (eds L) x) (j : ∃ y ∈ p, touches (eds L) y) : Front L x p := by
  intro D h t
  by_contra! k
  have fixed {e : Edge} (i : e ∈ eds L) {x y : ℕ} (u : Inc e x) (v : Inc e y) (r : D x) : D y := by
    by_contra l
    have d : x ≠ y := by rintro rfl;contradiction
    exact k _ _ r l (by rw [ordered_edges o,u.other v d o i];exact i)
  obtain ⟨e,l,b⟩ := m
  obtain ⟨y,i,f,n,z⟩ := j
  apply t _ i
  refine c.propagate (fun e => ∀ x, Inc e x → D x) ?_ l (fun _ v => fixed l b v h) n y z
  rintro e f ⟨_,l,w,_,u,v⟩ p y a
  exact fixed l v a (p _ u)

theorem unique_list (l : Route) : l.eraseDups.Nodup := by
  match l with
  | [] => exact .nil
  | x :: t =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,unique_list _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem unique_pins (j : b ∈ s.branches) : b.pins.Nodup := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp j
  exact (unique_list _).filter _

theorem branch_path [Nonempty (Fin n)] (a : Certificate (net E) s)
    (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ) (j : b ∈ s.branches) :
    ∃ x p y, b.path = some (arc x p y) ∧ Ear s.used (eds b.edges) x p y := by
  let q := piece j
  have l : nodes b.pins = pins q := pins_eq j
  obtain ⟨x,T,m⟩ : ∃ x T, b.pins = x :: T := by
    obtain ⟨y,h,_⟩ := other_pin a w k q (Classical.arbitrary _)
    rw [← l] at h
    cases e : b.pins with
    | nil => simp [e] at h
    | cons => exact ⟨_,_,rfl⟩
  rw [m] at l
  have t : x ∈ pins q := l ▸ (show x ∈ nodes (x :: T) from List.mem_cons_self)
  have d := unique_pins j
  rw [m,List.nodup_cons] at d
  have o : ∀ e ∈ b.edges, e.1 ≤ e.2 :=
    fun e i => graph_order _ e (a.valid.outside (q.property.sub i))
  have h : ∀ y ∈ T, y ∈ pins q := fun y u => by rw [← l];exact List.mem_cons_of_mem _ u
  obtain ⟨y,u,r⟩ := other_pin a w k q ⟨x,used_bound a.valid t.1⟩
  have t1 : y ∈ T := (List.mem_cons.mp (l.symm ▸ u : y ∈ nodes (x :: T))).resolve_left r
  have f := front_of_tips q.property.inside o t.2 ⟨y,t1,(h y t1).2⟩
  obtain ⟨p,v,b1,c,s1,e1,j1⟩ := explore_ok f d.1 le_rfl
  rw [ordered_edges o] at e1
  refine ⟨x,p,v,by simp [Branch.path,m,b1],t.1,(h _ c).1,s1,?_,e1⟩
  intro z u1 m1
  obtain ⟨e,j2,j3⟩ := links_inner u1 x v
  have n1 : z ∈ pins q := ⟨m1,e,e1 j2,j3⟩
  rw [← l,mem_nodes,List.mem_cons] at n1
  exact n1.elim (fun h => (arc_nodup.mp s1).2.1 (h ▸ u1)) (j1 _ u1)

end Xu.DMP
