import XuGraph.Chapter01.PathSplit

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z w : V}

namespace Chain

theorem zero_endpoints (p : Chain R x y) (h : p.length = 0) : x = y := by
  cases p with
  | nil => rfl
  | cons => simp [length,edges] at h

theorem no_start (p : Chain R x y) (nd : p.Simple) : x ∉ p.interior := by
  have eq : p.vertices = x :: p.vertices.tail := by cases p <;> rfl
  have h := List.nodup_cons.mp (show (x :: p.vertices.tail).Nodup from eq ▸ nd)
  exact fun m => h.1 ((List.dropLast_sublist _).subset m)

theorem no_end (p : Chain R x y) (nd : p.Simple) (pos : 0 < p.length) : y ∉ p.interior := by
  have h := (List.tail_sublist _).nodup nd
  rw [p.last_of_tail pos] at h
  exact fun m => h.disjoint m List.mem_cons_self

theorem endpoints_of_edge {ends : E → Sym2 V} (ok : Compatible R ends) (p : Chain R x y)
    {e : E} (he : e ∈ p.edges) :
    ∃ a b, a ∈ p.vertices ∧ b ∈ p.vertices ∧ ends e = s(a,b) ∧ (p.Simple → a ≠ b) := by
  induction p with
  | nil => simp [edges] at he
  | @cons a b c f step p ih =>
    rcases List.mem_cons.mp he with rfl|he
    · refine ⟨a,b,List.mem_cons_self,List.mem_cons_of_mem _ p.start_mem,ok step,?_⟩
      exact fun h eq => (List.nodup_cons.mp h).1 (eq.symm ▸ p.start_mem)
    obtain ⟨u,v,hu,hv,r,ne⟩ := ih he
    exact ⟨u,v,List.mem_cons_of_mem _ hu,List.mem_cons_of_mem _ hv,r,
      fun h => ne (List.nodup_cons.mp h).2⟩

theorem edges_disjoint {ends : E → Sym2 V} (ok : Compatible R ends)
    (p : Chain R x y) (q : Chain R z w) (h : p.vertices.Disjoint q.vertices) :
    p.edges.Disjoint q.edges := by
  refine List.disjoint_left.mpr fun e he hq => ?_
  obtain ⟨u,v,hu,_,r,_⟩ := p.endpoints_of_edge ok he
  exact h hu (q.vertex_of_edge ok hq (show u ∈ ends e by rw [r]; simp))

theorem edges_disjoint_at {ends : E → Sym2 V} (ok : Compatible R ends)
    (p : Chain R x y) (q : Chain R z w) (hs : p.Simple)
    {v : V} (h : ∀ u ∈ p.vertices, u ∈ q.vertices → u = v) : p.edges.Disjoint q.edges := by
  refine List.disjoint_left.mpr fun e he hq => ?_
  obtain ⟨a,b,ha,hb,r,ne⟩ := p.endpoints_of_edge ok he
  have av := h a ha (q.vertex_of_edge ok hq (by rw [r]; simp))
  have bv := h b hb (q.vertex_of_edge ok hq (by rw [r]; simp))
  exact ne hs (av.trans bv.symm)

theorem assemble {ends : E → Sym2 V} (ok : Compatible R ends)
    (l : Chain R x y) (c : Chain R y z) (r : Chain R z w)
    (hl : l.Arm) (hc : c.Simple) (hr : r.Trail ∧ r.vertices.dropLast.Nodup)
    (pos : 0 < c.length) (dis : l.vertices.Disjoint r.vertices)
    (left : ∀ u ∈ c.vertices, u ∈ l.vertices → u = y)
    (right : ∀ u ∈ c.vertices, u ∈ r.vertices → u = z) :
    (l.append (c.append r)).Path := by
  have d₁ := c.edges_disjoint_at ok l hc left
  have d₂ := c.edges_disjoint_at ok r hc right
  have d₃ := l.edges_disjoint ok r dis
  constructor
  · rw [Trail,append_edges,append_edges,List.nodup_append',List.nodup_append',
      List.disjoint_append_right]
    exact ⟨hl.1,⟨(c.simple_path ok hc).1,hr.1,d₂⟩,d₁.symm,d₃⟩
  rw [interior_append l c r pos,List.nodup_append',List.nodup_append',List.disjoint_append_right]
  have sl := (List.tail_sublist l.vertices).subset
  have sr := (List.dropLast_sublist r.vertices).subset
  have sc := c.interior_sub.subset
  refine ⟨hl.2,⟨(c.simple_path ok hc).2,hr.2,?_⟩,?_,?_⟩
  · exact List.disjoint_left.mpr fun u hu hv =>
      c.no_end hc pos ((right u (sc hu) (sr hv)) ▸ hu)
  · exact List.disjoint_left.mpr fun u hu hv =>
      c.no_start hc ((left u (sc hv) (sl hu)) ▸ hv)
  · exact List.disjoint_left.mpr fun _ hu hv => dis (sl hu) (sr hv)

end Chain
namespace UGraph
variable (G : UGraph V E)

theorem short_bridge (h : G.Connected) (p : G.Walk x y) (q : G.Walk z w) :
    ∃ u ∈ p.vertices, ∃ v ∈ q.vertices, ∃ c : G.Walk u v, c.Simple ∧
      (∀ a ∈ c.vertices, a ∈ p.vertices → a = u) ∧
      (∀ a ∈ c.vertices, a ∈ q.vertices → a = v) := by
  classical
  let possible (n : ℕ) := ∃ u ∈ p.vertices, ∃ v ∈ q.vertices,
    ∃ c : G.Walk u v, c.Simple ∧ c.length = n
  have feasible : ∃ n, possible n := by
    obtain ⟨b⟩ := Chain.of_reach (R := fun e a d => G.ends e = s(a,d)) (h x z)
    obtain ⟨c,nd,_⟩ := b.erase_repetitions
    exact ⟨_,x,p.start_mem,z,q.start_mem,c,nd,rfl⟩
  obtain ⟨u,hu,v,hv,c,nd,len⟩ := Nat.find_spec feasible
  refine ⟨u,hu,v,hv,c,nd,?_,?_⟩
  · intro a ha hpa
    obtain ⟨l,r,_,sr,eq⟩ := c.split_at ha
    have min := Nat.find_min' feasible
      (show possible r.length from ⟨a,hpa,v,hv,r,sr.nodup nd,rfl⟩)
    rw [Chain.length,eq,List.length_append] at len
    exact (l.zero_endpoints (by unfold Chain.length at *; omega)).symm
  · intro a ha hqa
    obtain ⟨l,r,sl,_,eq⟩ := c.split_at ha
    have min := Nat.find_min' feasible
      (show possible l.length from ⟨u,hu,a,hqa,l,sl.nodup nd,rfl⟩)
    rw [Chain.length,eq,List.length_append] at len
    exact r.zero_endpoints (by unfold Chain.length at *; omega)

theorem longest_intersect (h : G.Connected) (p : G.Walk x y) (q : G.Walk z w)
    (hp : p.Longest) (hq : q.Longest) : ∃ a ∈ p.vertices, a ∈ q.vertices := by
  by_contra! dis
  obtain ⟨u,hu,v,hv,c,nd,left,right⟩ := G.short_bridge h p q
  have pos : 0 < c.length := Nat.pos_of_ne_zero fun eq =>
    dis u hu ((c.zero_endpoints eq).symm ▸ hv)
  have sym : ∀ ⦃e a b⦄, G.ends e = s(a,b) → G.ends e = s(b,a) :=
    fun _ _ _ r => r.trans (Sym2.eq_swap ..)
  obtain ⟨a,l,hl,lp,sl⟩ := p.half sym hp.1 hu
  obtain ⟨b,t,ht,tq,st⟩ := q.half sym hq.1 hv
  let r := t.reverse sym
  have sr : r.vertices ⊆ q.vertices := by
    rw [show r = _ from rfl,Chain.reverse_vertices]
    exact fun _ hm => st (List.mem_reverse.mp hm)
  have hr : r.Trail ∧ r.vertices.dropLast.Nodup := by
    unfold r
    rw [Chain.Trail,Chain.reverse_edges,List.nodup_reverse,Chain.reverse_vertices,
      List.dropLast_reverse,List.nodup_reverse]
    exact ht
  have path := Chain.assemble (ends := G.ends) (fun _ _ _ a => a) l c r hl nd hr pos
    (List.disjoint_left.mpr fun i hi hj => dis i (sl hi) (sr hj))
    (fun i hi hj => left i hi (sl hj)) (fun i hi hj => right i hi (sr hj))
  have longer := hp.2 _ path
  have le := hq.2 p hp.1
  have len : r.length = t.length := by unfold r Chain.length;rw [Chain.reverse_edges,List.length_reverse]
  rw [Chain.append_length,Chain.append_length,len] at longer
  omega

end UGraph
end Xu
