import XuGraph.Chapter05.ThinTrails

namespace Xu.Alternation
open Set
open scoped symmDiff
variable {V E : Type*} {G : UGraph V E} {M N D : Set E} {x y v : V} {p : G.Walk x y}

theorem Thin.through [Finite E] (d : Thin G D) (l : G.Loopless) (v : V) :
    ∃ x y, ∃ p : G.Walk x y, v ∈ p.vertices ∧ Whole G D p := by
  classical
  letI := Fintype.ofFinite E
  let L := (Finset.range (Fintype.card E + 1)).filter
    (fun n => ∃ x y, ∃ p : G.Walk x y, v ∈ p.vertices ∧ p.Trail ∧ p.edgeSupport ⊆ D ∧ p.length = n)
  have mem {x y : V} (p : G.Walk x y) (i : v ∈ p.vertices) (t : p.Trail)
      (s : p.edgeSupport ⊆ D) : p.length ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (List.Nodup.length_le_card t)),
      x,y,p,i,t,s,rfl⟩
  obtain ⟨n,m,top⟩ := L.exists_max_image id
    ⟨_,mem (.nil v) List.mem_cons_self .nil (by simp [Chain.edgeSupport,Chain.edges])⟩
  obtain ⟨x,y,p,i,t,s,rfl⟩ := (Finset.mem_filter.mp m).2
  refine ⟨x,y,p,i,t,s,?_⟩
  intro w r e j u
  by_cases a : x = w
  · subst w
    obtain ⟨z,h⟩ := Sym2.mem_iff_exists.mp u
    by_contra out
    let q : G.Walk z y := .cons e (h.trans Sym2.eq_swap) p
    have k : q.edgeSupport ⊆ D := by
      intro f o
      rcases List.mem_cons.mp o with rfl|o
      · exact j
      exact s o
    have z := top _ (mem q (List.mem_cons_of_mem _ i) (List.nodup_cons.mpr ⟨out,t⟩) k)
    exact Nat.not_succ_le_self _ z
  by_cases b : y = w
  · subst w
    obtain ⟨z,h⟩ := Sym2.mem_iff_exists.mp u
    by_contra out
    let q := p.snoc e h
    have k : q.edgeSupport ⊆ D := by
      intro f o
      unfold q at o
      rw [Chain.mem_edgeSupport,Chain.snoc,Chain.append_edges,Chain.edges,Chain.edges] at o
      rcases List.mem_append.mp o with m|m
      · exact s m
      exact List.mem_singleton.mp m ▸ j
    have tr : q.Trail := by
      unfold q
      rw [Chain.Trail,Chain.snoc,Chain.append_edges,List.nodup_append]
      exact ⟨t,List.nodup_singleton _,fun _ m _ g eq => out ((eq.trans (List.mem_singleton.mp g)) ▸ m)⟩
    have k' : v ∈ q.vertices := by rw [Chain.snoc_vertices];exact List.mem_append_left _ i
    have z := top _ (mem q k' tr k)
    change q.length ≤ p.length at z
    unfold q at z
    rw [Chain.snoc,Chain.append_length] at z
    exact Nat.not_succ_le_self _ z
  exact d.inside l t s r a b j u

def Linked (G : UGraph V E) (D : Set E) (x y : V) :=
  Relation.ReflTransGen (fun u v => ∃ e ∈ D, G.step e u v) x y

theorem linked_ends (s : p.edgeSupport ⊆ D) : Linked G D x y := by
  induction p with
  | nil => exact .refl
  | cons e t _ ih =>
    exact .head ⟨e,s List.mem_cons_self,t⟩ (ih (fun _ k => s (List.mem_cons_of_mem _ k)))

theorem Linked.symm (a : Linked G D x y) : Linked G D y x :=
  Relation.ReflTransGen.symmetric (fun _ _ ⟨e,m,h⟩ => ⟨e,m,h.trans Sym2.eq_swap⟩) a

theorem linked_mem (s : p.edgeSupport ⊆ D) (a : v ∈ p.vertices) : Linked G D x v := by
  induction p with
  | nil => rw [Chain.vertices,List.mem_singleton] at a;subst v;exact .refl
  | cons e h _ ih =>
    rcases List.mem_cons.mp a with rfl|b
    · exact .refl
    exact .head ⟨e,s List.mem_cons_self,h⟩ (ih (fun _ k => s (List.mem_cons_of_mem _ k)) b)

theorem Whole.linked (h : Whole G D p) (a : v ∈ p.vertices) (w : V) :
    w ∈ p.vertices ↔ Linked G D v w := by
  constructor
  · intro i
    exact Relation.ReflTransGen.trans (linked_mem h.2.1 a).symm (linked_mem h.2.1 i)
  intro i
  induction i with
  | refl => exact a
  | @tail _ b _ j ih =>
    obtain ⟨e,m,z⟩ := j
    exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ g => g)
      (h.2.2 _ ih e m (by rw [UGraph.Inc,z];exact Sym2.mem_mk_left _ _))
      (by rw [z];exact Sym2.mem_mk_right _ _)

theorem Whole.edges (h : Whole G D p) (a : v ∈ p.vertices) (e : E) :
    e ∈ p.edges ↔ e ∈ D ∧ Linked G D v (G.endpoint e false) := by
  refine ⟨fun m => ⟨h.2.1 m,(h.linked a _).mp ?_⟩,fun z =>
    h.2.2 _ ((h.linked a _).mpr z.2) _ z.1 (G.endpoint_mem _ _)⟩
  exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ g => g) m (G.endpoint_mem _ _)

end Xu.Alternation
