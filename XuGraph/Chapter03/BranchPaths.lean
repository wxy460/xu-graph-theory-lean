import XuGraph.Chapter03.GraphBranches

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {H B : Subgraph G.Inc} {x y z : V} {e f : E}

def Via (G : UGraph V E) (H B : Subgraph G.Inc) (x y : V) :=
  ∃ p : G.Walk x y, (∀ d ∈ p.edges, d ∈ B.edges) ∧ ∀ v ∈ p.interior, v ∉ H.verts

theorem Via.join (a : G.Via H B x y) (b : G.Via H B y z) (m : y ∉ H.verts) :
    G.Via H B x z := by
  obtain ⟨p,u,i⟩ := a
  obtain ⟨q,v,j⟩ := b
  refine ⟨p.append q,?_,join_outside i j m⟩
  rw [Chain.append_edges]
  exact fun d h => (List.mem_append.mp h).elim (u d) (v d)

theorem via_edge (m : e ∈ B.edges) (a : G.Inc e x) (b : G.Inc e y) :
    G.Via H B x y := by
  by_cases n : x = y
  · subst y
    exact ⟨.nil x,by simp [Chain.edges],by simp [Chain.interior,Chain.vertices]⟩
  have k : G.ends e = s(x,y) := (Sym2.mem_and_mem_iff n).mp ⟨a,b⟩
  exact ⟨.cons e k (.nil _),by simpa [Chain.edges] using m,
    by simp [Chain.interior,Chain.vertices]⟩

theorem via_branch {a : ↥(H.edgesᶜ : Set E)} (u : e ∈ (G.hBranch H a).edges)
    (r : Relation.ReflTransGen (G.outsideStep H) e f) (i : G.Inc e x) (j : G.Inc f y) :
    G.Via H (G.hBranch H a) x y := by
  induction r generalizing y with
  | refl => exact via_edge u i j
  | @tail d f p k ih =>
    have v : f ∈ (G.hBranch H a).edges := Relation.ReflTransGen.trans u (p.tail k)
    obtain ⟨w,h,b,c⟩ := k
    exact (ih b).join (via_edge v c j) h

theorem Via.path (a : G.Via H B x y) :
    ∃ p : G.Walk x y, p.Simple ∧ p.Path ∧
      (∀ d ∈ p.edges, d ∈ B.edges) ∧ ∀ v ∈ p.interior, v ∉ H.verts := by
  obtain ⟨p,k,j⟩ := a
  obtain ⟨q,s,v,d⟩ := p.erase_repetitions
  refine ⟨q,s,Chain.simple_path (ends := G.ends) (fun _ _ _ h => h) q s,
    fun _ h => k _ (d.subset h),?_⟩
  intro w m
  have b := v.subset (q.interior_sub.subset m)
  have ne : w ≠ x := fun t => q.no_start s (t ▸ m)
  have t : 0 < q.length := by
    cases q
    · simp [Chain.interior,Chain.vertices] at m
    simp [Chain.length,Chain.edges]
  have r : w ≠ y := fun eq => q.no_end s t (eq ▸ m)
  have h : 0 < p.length := by
    cases p
    · exact (ne (List.mem_singleton.mp b)).elim
    simp [Chain.length,Chain.edges]
  have eq : p.vertices = x :: p.vertices.tail := by cases p <;> rfl
  rw [eq,p.last_of_tail h] at b
  exact j _ ((List.mem_append.mp ((List.mem_cons.mp b).resolve_left ne)).resolve_right
    (fun l => r (List.mem_singleton.mp l)))

theorem IsBranch.via (b : G.IsBranch H B) (i : x ∈ B.verts) (j : y ∈ B.verts) :
    G.Via H B x y := by
  obtain ⟨a,rfl⟩ := b
  obtain ⟨e,u,p⟩ := i
  obtain ⟨f,v,q⟩ := j
  let i : ↥(H.edgesᶜ : Set E) := ⟨e,branch_out (G := G) (H := H) (a := a) u⟩
  let j : ↥(H.edgesᶜ : Set E) := ⟨f,branch_out (G := G) (H := H) (a := a) v⟩
  have h : (G.branchSetoid H).r a i := u
  have k : (G.branchSetoid H).r a j := v
  exact via_branch u ((G.branchSetoid H).trans ((G.branchSetoid H).symm h) k) p q

theorem IsBranch.path (b : G.IsBranch H B) (i : x ∈ B.verts) (j : y ∈ B.verts) :
    ∃ p : G.Walk x y, p.Simple ∧ p.Path ∧
      (∀ d ∈ p.edges, d ∈ B.edges) ∧ ∀ v ∈ p.interior, v ∉ H.verts :=
  (b.via i j).path

theorem walk_in_restrict (p : G.Walk x y) (m : ∀ d ∈ p.edges, d ∈ B.edges)
    (i : x ∈ B.verts) (j : y ∈ B.verts) :
    Relation.ReflTransGen (G.restrict B).Adj ⟨x,i⟩ ⟨y,j⟩ := by
  induction p with
  | nil => exact .refl
  | @cons x z y e k p ih =>
    have a := m e List.mem_cons_self
    have u : z ∈ B.verts := B.closed a (by rw [Inc,k];simp)
    refine .head ⟨⟨e,a⟩,?_⟩ (ih (fun _ h => m _ (List.mem_cons_of_mem _ h)) u j)
    apply Sym2.map.injective Subtype.val_injective
    rw [G.restrict_ends]
    exact k

theorem IsBranch.connected (b : G.IsBranch H B) : (G.restrict B).Connected := by
  intro x y
  obtain ⟨p,k,_⟩ := b.via x.property y.property
  exact walk_in_restrict p k x.property y.property

theorem outside_end_of_relation (r : Relation.ReflTransGen (G.outsideStep H) e f)
    (n : e ≠ f) : ∃ x ∉ H.verts, G.Inc f x := by
  cases r with
  | refl => exact (n rfl).elim
  | tail _ k => obtain ⟨x,u,_,j⟩ := k;exact ⟨x,u,j⟩

theorem branch_relation_iff (a b : ↥(H.edgesᶜ : Set E)) :
    (G.branchSetoid H).r a b ↔ G.JoinedEdges H a.val b.val := by
  refine ⟨fun r => ?_,fun ⟨_,_,_,i,j,p⟩ => p.link i j⟩
  by_cases n : a.val = b.val
  · obtain rfl := Subtype.ext n
    exact ⟨_,_,.cons a.val (G.at_pair a.val).symm (.nil _),rfl,rfl,
      by simpa [Chain.edges] using (show a.val ∉ H.edges from a.property),
      by simp [Chain.interior,Chain.vertices]⟩
  obtain ⟨x,m,i⟩ := outside_end_of_relation ((G.branchSetoid H).symm r) (Ne.symm n)
  obtain ⟨y,k,j⟩ := outside_end_of_relation r n
  obtain ⟨w,t⟩ := Sym2.mem_iff_exists.mp i
  obtain ⟨v,u⟩ := Sym2.mem_iff_exists.mp j
  let l : G.Walk w x := .cons a.val (t.trans (Sym2.eq_swap ..)) (.nil _)
  let d : G.Walk y v := .cons b.val u (.nil _)
  obtain ⟨p,e,o⟩ := via_branch (a := a) (G := G) (H := H)
    (e := a.val) (.refl) r i j
  refine ⟨w,v,(l.append p).append d,?_,?_,?_,?_⟩
  · simp [l,Chain.append_edges,Chain.edges]
  · simp [d,Chain.append_edges,Chain.edges]
  · intro z a'
    simp only [Chain.append_edges,List.mem_append] at a'
    rcases a' with (a'|a')|a'
    · obtain rfl := List.mem_singleton.mp a';exact a.property
    · exact branch_out (a := a) (e z a')
    obtain rfl := List.mem_singleton.mp a';exact b.property
  · apply join_outside _ _ k
    · apply join_outside _ o m
      simp [l,Chain.interior,Chain.vertices]
    simp [d,Chain.interior,Chain.vertices]

end Xu.UGraph
