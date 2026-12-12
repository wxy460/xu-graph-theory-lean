import XuGraph.Chapter01.EulerCriteria

namespace Xu.Chain
variable {V E : Type*} {R : Option E → V → V → Prop} {S : E → V → V → Prop}
  {x y : V}

theorem split_step {F : Type*} {T : F → V → V → Prop} (p : Chain T x y) {e : F}
    (m : e ∈ p.edges) :
    ∃ a b, ∃ h : T e a b, ∃ l : Chain T x a, ∃ r : Chain T b y, p = l.append (.cons e h r) := by
  induction p with
  | nil => cases m
  | cons f h q ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,_,h,.nil _,q,rfl⟩
    obtain ⟨a,b,h',l,r,rfl⟩ := ih m
    exact ⟨a,b,h',.cons f h l,r,rfl⟩

theorem without_extra (step : ∀ ⦃e a b⦄, R (some e) a b → S e a b)
    (p : Chain R x y) (h : none ∉ p.edges) :
    ∃ q : Chain S x y, q.vertices = p.vertices ∧ q.edges.map some = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e a p ih =>
    cases e with
    | none => exact (h List.mem_cons_self).elim
    | some e =>
      obtain ⟨q,v,l⟩ := ih (fun m => h (List.mem_cons_of_mem _ m))
      exact ⟨.cons e (step a) q,congrArg (List.cons _) v,congrArg (List.cons _) l⟩

theorem euler_cut (step : ∀ ⦃e a b⦄, R (some e) a b → S e a b)
    (h : Eulerian R) : ∃ a b, R none a b ∧ EulerFrom S b a := by
  obtain ⟨x,p,hp⟩ := h
  obtain ⟨a,b,ab,l,r,rfl⟩ := p.split_step (hp.2.1 none)
  let w := r.append l
  have perm : (none :: w.edges).Perm (l.append (.cons none ab r)).edges := by
    unfold w
    rw [r.append_edges,l.append_edges,edges]
    exact List.perm_append_comm (l₁ := none :: r.edges) (l₂ := l.edges)
  obtain ⟨out,nd⟩ := List.nodup_cons.mp (perm.nodup_iff.mpr hp.1)
  obtain ⟨q,m,k⟩ := w.without_extra step out
  refine ⟨a,b,ab,q,?_,?_,?_⟩
  · exact List.Nodup.of_map some (k.symm ▸ nd)
  · intro e
    have inside := (List.mem_cons.mp (perm.mem_iff.mpr (hp.2.1 (some e)))).resolve_left
      (by simp)
    rw [← k] at inside
    exact (List.mem_map_of_injective (Option.some_injective _)).mp inside
  intro v
  rw [m,show w = r.append l from rfl,mem_append]
  have inside := hp.2.2 v
  rw [mem_append,vertices,List.mem_cons] at inside
  rcases inside with a|e|b
  · exact .inr a
  · exact .inr (e.symm ▸ l.end_mem)
  exact .inl b

theorem reverse_euler {F : Type*} {T : F → V → V → Prop}
    (sym : ∀ ⦃e a b⦄, T e a b → T e b a) (h : EulerFrom T x y) : EulerFrom T y x := by
  obtain ⟨p,tr,all,cover⟩ := h
  refine ⟨p.reverse sym,?_,?_,?_⟩
  · rw [Trail,reverse_edges,List.nodup_reverse]
    exact tr
  · intro e
    rw [reverse_edges,List.mem_reverse]
    exact all e
  intro v
  rw [reverse_vertices,List.mem_reverse]
  exact cover v

end Xu.Chain
