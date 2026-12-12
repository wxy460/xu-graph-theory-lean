import XuGraph.Chapter03.FaceSigns
import XuGraph.Chapter01.DirectedBypass

namespace Xu
open Finset
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {x y : V}

namespace Chain
variable {R : E → V → V → Prop}

theorem constant_drop (p : Chain R x y) (P : V → Prop)
    (r : ∀ u ∈ p.vertices.dropLast, ∀ v ∈ p.vertices.dropLast, (∃ e, R e u v) → (P u ↔ P v)) :
    ∀ v ∈ p.vertices.dropLast, P x ↔ P v := by
  induction p with
  | nil => simp [vertices]
  | @cons a b c e s p ih =>
    have t : p.vertices ≠ [] := by cases p <;> simp [vertices]
    rw [vertices,List.dropLast_cons_of_ne_nil t] at r ⊢
    intro v m
    rcases List.mem_cons.mp m with rfl|k
    · rfl
    have u : b ∈ p.vertices.dropLast := by
      cases p with
      | nil => cases k
      | cons _ _ q =>
        rw [vertices,List.dropLast_cons_of_ne_nil (by cases q <;> simp [vertices])]
        exact List.mem_cons_self
    exact (r a List.mem_cons_self b (List.mem_cons_of_mem _ u) ⟨e,s⟩).trans
      (ih (fun l ml j mj => r l (List.mem_cons_of_mem _ ml) j (List.mem_cons_of_mem _ mj)) v k)

theorem constant_interior (p : Chain R x y) (P : V → Prop)
    (r : ∀ u ∈ p.interior, ∀ v ∈ p.interior, (∃ e, R e u v) → (P u ↔ P v)) :
    ∀ u ∈ p.interior, ∀ v ∈ p.interior, P u ↔ P v := by
  cases p with
  | nil => simp [interior,vertices]
  | cons _ _ q =>
    exact fun u hu v hv => (q.constant_drop P r u hu).symm.trans (q.constant_drop P r v hv)

theorem split_simple_cycle {p : Chain R x x} (a : p.HamiltonCycle) (n : x ≠ y) :
    ∃ l : Chain R x y, ∃ r : Chain R y x, l.Simple ∧ r.Simple ∧
      ∀ u, u ∈ l.vertices ∨ u ∈ r.vertices := by
  obtain ⟨l,r,eq⟩ := p.split_vertex (a.2 y)
  have left : 0 < l.length := Nat.pos_of_ne_zero fun z => n (l.zero_endpoints z)
  have right : 0 < r.length := Nat.pos_of_ne_zero fun z => n (r.zero_endpoints z).symm
  have h := a.1.2.1
  rw [eq,tail_append,List.nodup_append] at h
  refine ⟨l,r,?_,?_,fun u => by have := a.2 u; rwa [eq,mem_append] at this⟩
  · rw [Simple,l.first_tail,List.nodup_cons]
    refine ⟨fun m => h.2.2 _ m _ ?_ rfl,h.1⟩
    rw [r.last_of_tail right]
    exact List.mem_append_right _ List.mem_cons_self
  rw [Simple,r.first_tail,List.nodup_cons]
  refine ⟨fun m => h.2.2 _ ?_ _ m rfl,h.2.1⟩
  rw [l.last_of_tail left]
  exact List.mem_append_right _ List.mem_cons_self

theorem mem_inter_of_ne (p : Chain R x y) {z : V} (m : z ∈ p.vertices) (u : z ≠ x) (v : z ≠ y) :
    z ∈ p.interior := by
  have a : 0 < p.length := by
    cases p with
    | nil => exact (u (List.mem_singleton.mp m)).elim
    | cons => exact Nat.succ_pos _
  rw [p.first_tail,p.last_of_tail a,List.mem_cons,List.mem_append,List.mem_singleton] at m
  exact (m.resolve_left u).resolve_right v

end Chain

namespace UGraph

theorem local_constant {S : Set V}
    (r : ∀ a ∈ S, a ≠ x → a ≠ y → ∀ b, G.Adj a b → b ∈ S)
    (n : x ≠ y) (p : G.Walk x y) (s : p.Simple) :
    ∀ a ∈ p.interior, ∀ b ∈ p.interior, a ∈ S ↔ b ∈ S := by
  have pos : 0 < p.length := Nat.pos_of_ne_zero fun t => n (p.zero_endpoints t)
  have ok (a : V) (m : a ∈ p.interior) (h : a ∈ S) :=
    r a h (fun e => p.no_start s (e ▸ m)) (fun e => p.no_end s pos (e ▸ m))
  exact p.constant_interior (· ∈ S) fun a ha b hb e =>
    ⟨fun t => ok a ha t b e,fun t => ok b hb t a (G.adj_symm e)⟩

theorem half_piece {S : Set V} (a : x ∈ S) (b : y ∈ S) (n : x ≠ y)
    (i : ∃ z ∈ S, z ≠ x ∧ z ≠ y) {u : V} (o : u ∉ S)
    (r : ∀ a ∈ S, a ≠ x → a ≠ y → ∀ b, G.Adj a b → b ∈ S)
    (p : G.Walk x y) (q : G.Walk y x) (s : p.Simple) (t : q.Simple)
    (cover : ∀ v, v ∈ p.vertices ∨ v ∈ q.vertices) (m : u ∈ q.vertices) :
    ∀ v, v ∈ p.vertices ↔ v ∈ S := by
  have mi := q.mem_inter_of_ne m (fun e => o (e.symm ▸ b)) (fun e => o (e.symm ▸ a))
  have sub (v : V) (h : v ∈ S) : v ∈ p.vertices := by
    by_cases e : v = x
    · exact e.symm ▸ p.start_mem
    by_cases f : v = y
    · exact f.symm ▸ p.end_mem
    refine (cover v).resolve_right fun w => o ?_
    exact (local_constant (fun v l i j => r v l j i) n.symm q t v
      (q.mem_inter_of_ne w f e) u mi).mp h
  obtain ⟨z,j,l,d⟩ := i
  intro v
  refine ⟨fun k => ?_,sub v⟩
  by_cases e : v = x
  · exact e.symm ▸ a
  by_cases f : v = y
  · exact f.symm ▸ b
  exact (local_constant r n p s z (p.mem_inter_of_ne (sub z j) l d) v
    (p.mem_inter_of_ne k e f)).mp j

theorem hamilton_piece [Fintype V] {S : Set V} (h : G.Hamiltonian)
    (a : x ∈ S) (b : y ∈ S) (n : x ≠ y)
    (i : ∃ z ∈ S, z ≠ x ∧ z ≠ y) (o : Sᶜ.Nonempty)
    (r : ∀ a ∈ S, a ≠ x → a ≠ y → ∀ b, G.Adj a b → b ∈ S) :
    ∃ p : G.Walk x y, p.Simple ∧ ∀ v, v ∈ p.vertices ↔ v ∈ S := by
  obtain ⟨u,ou⟩ := o
  obtain ⟨d,ham⟩ := h.at_vertex x
  obtain ⟨p,q,s,t,c⟩ := Chain.split_simple_cycle ham n
  rcases c u with m|m
  · have l := half_piece b a n.symm (by obtain ⟨z,j,k,l⟩ := i;exact ⟨z,j,l,k⟩) ou
      (fun v w e f => r v w f e) q p t s (fun v => (c v).symm) m
    refine ⟨q.reverse (fun _ _ _ e => e.trans (Sym2.eq_swap ..)),?_,?_⟩
    · rw [Chain.Simple,Chain.reverse_vertices,List.nodup_reverse]
      exact t
    intro v
    rw [Chain.reverse_vertices,List.mem_reverse,l]
  exact ⟨p,s,half_piece a b n i ou r p q s t c m⟩

theorem HamiltonEdges.spans [Fintype V] {C : Finset E} (h : G.HamiltonEdges C) :
    (G.onEdges C).Hamiltonian := by
  classical
  obtain ⟨⟨x,p,c,k⟩,n⟩ := h
  obtain ⟨q,m,b⟩ := G.restrict_edges p fun e he => (k e).mpr he
  have l : q.length = p.length := by rw [Chain.length,Chain.length,← b,List.length_map]
  have e : C = p.edges.toFinset := by ext i;rw [List.mem_toFinset,k]
  rw [e,List.toFinset_card_of_nodup c.2.2] at n
  refine ⟨x,q,Chain.HamiltonCycle.of_length ⟨l.symm ▸ c.1,by rw [m];exact c.2.1,?_⟩ (l.trans n)⟩
  apply List.Nodup.of_map Subtype.val
  rw [b]
  exact c.2.2

theorem pull_piece (f : W ↪ V) (r : ∀ a b, G.Adj (f a) (f b) → H.Adj a b)
    {a b : W} (p : G.Walk x y) (u : f a = x) (v : f b = y)
    (s : ∀ z ∈ p.vertices, z ∈ Set.range f) :
    ∃ q : H.Walk a b, q.vertices.map f = p.vertices := by
  induction p generalizing a with
  | nil =>
    obtain rfl := f.injective (u.trans v.symm)
    exact ⟨.nil _,by simp only [Chain.vertices,List.map_cons,List.map_nil,u]⟩
  | @cons x z y e step p ih =>
    obtain ⟨d,m⟩ := s z (List.mem_cons_of_mem _ p.start_mem)
    obtain ⟨q,eq⟩ := ih m v fun w h => s w (List.mem_cons_of_mem _ h)
    obtain ⟨i,k⟩ := r a d (by rw [u,m];exact ⟨_,step⟩)
    exact ⟨.cons i k q,by rw [Chain.vertices,Chain.vertices,List.map_cons,eq,u]⟩

theorem hamilton_fragment [Fintype V] (f : W ↪ V) (h : G.Hamiltonian)
    {a b : W} (n : a ≠ b) (i : ∃ z, z ≠ a ∧ z ≠ b) (o : (Set.range f)ᶜ.Nonempty)
    (s : ∀ u, u ≠ a → u ≠ b → ∀ v, G.Adj (f u) v → v ∈ Set.range f)
    (r : ∀ u v, G.Adj (f u) (f v) → H.Adj u v) :
    Chain.HamiltonPath H.step a b := by
  obtain ⟨z,x,y⟩ := i
  obtain ⟨p,nd,k⟩ := hamilton_piece h (Set.mem_range_self a) (Set.mem_range_self b)
    (f.injective.ne n) ⟨f z,Set.mem_range_self _,f.injective.ne x,f.injective.ne y⟩ o (by
      rintro _ ⟨u,rfl⟩ l m
      exact s u (fun e => l (congrArg f e)) (fun e => m (congrArg f e)))
  obtain ⟨q,eq⟩ := pull_piece f r p rfl rfl fun t => (k t).mp
  have j : q.Simple := List.Nodup.of_map f (eq.symm ▸ nd)
  refine ⟨q,⟨q.simple_path (ends := H.ends) (fun _ _ _ h => h) j,fun v => ?_⟩,j⟩
  have m := (k _).mpr (Set.mem_range_self v)
  rw [← eq,List.mem_map] at m
  obtain ⟨w,l,t⟩ := m
  exact f.injective t ▸ l

end UGraph
end Xu
