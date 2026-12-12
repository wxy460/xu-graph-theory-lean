import XuGraph.Chapter01.HamiltonParts
import XuGraph.Chapter01.EulerExamples
import XuGraph.Chapter01.Rotation

namespace Xu
open Finset
variable {V E F : Type*} {R : E → V → V → Prop} {S : F → V → V → Prop} {x y : V}

namespace Chain

theorem copy_vertices (transfer : ∀ ⦃a b⦄, (∃ e, R e a b) → ∃ f, S f a b) (p : Chain R x y) :
    ∃ q : Chain S x y, q.vertices = p.vertices := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | cons e h p ih =>
    obtain ⟨f,k⟩ := transfer ⟨e,h⟩
    obtain ⟨q,r⟩ := ih
    exact ⟨.cons f k q,congrArg (List.cons _) r⟩

theorem copy_length (p : Chain R x y) (q : Chain S x y) (eq : q.vertices = p.vertices) :
    q.length = p.length := by
  have len := congrArg List.length eq
  rw [length_vertices,length_vertices] at len
  exact Nat.succ.inj len

variable [Fintype V]

theorem simple_of_cover (p : Chain R x y) (all : ∀ v, v ∈ p.vertices)
    (n : p.length + 1 = Fintype.card V) : p.Simple := by
  classical
  have full : p.vertices.toFinset = univ := eq_univ_of_forall fun v => List.mem_toFinset.mpr (all v)
  suffices h : #p.vertices.toFinset = p.vertices.length from
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (p.vertices : Multiset V))).mp h
  rw [full,card_univ,p.length_vertices,n]

theorem max_of_cover (p : Chain R x y) (nd : p.Simple)
    (all : ∀ v, v ∈ p.vertices) : p.MaximalLength := by
  refine ⟨nd,?_⟩
  intro u v q b
  have l := List.Nodup.length_le_card b
  rw [q.length_vertices,← p.span_length nd all] at l
  omega

theorem cut_hamilton {p : Chain R x x} (hc : p.HamiltonCycle) {e : E} (m : e ∈ p.edges) :
    ∃ a b, R e a b ∧ ∃ q : Chain R b a, q.Simple ∧ (∀ v, v ∈ q.vertices) ∧ e ∉ q.edges := by
  obtain ⟨a,b,h,l,r,rfl⟩ := p.split_step m
  let q := r.append l
  have perm : (e :: q.edges).Perm (l.append (.cons e h r)).edges := by
    unfold q
    rw [append_edges,append_edges,edges]
    exact List.perm_append_comm (l₁ := e :: r.edges) (l₂ := l.edges)
  have all (v : V) : v ∈ q.vertices := by
    have k := hc.2 v
    rw [splice_vertices,List.mem_append] at k
    exact (mem_append ..).mpr k.symm
  have len : q.length + 1 = Fintype.card V := perm.length_eq.trans hc.length_eq
  exact ⟨a,b,h,q,q.simple_of_cover all len,all,(List.nodup_cons.mp (perm.nodup_iff.mpr hc.1.2.2)).1⟩

end Chain

namespace UGraph
variable (G : UGraph V E) [Fintype V]

theorem transfer_hamilton {H : UGraph V F} (n : 3 ≤ G.order) (adj : ∀ u v, G.Adj u v → H.Adj u v)
    (h : G.Hamiltonian) : H.Hamiltonian := by
  obtain ⟨a,p,hp⟩ := h
  obtain ⟨q,eq⟩ := p.copy_vertices (S := H.step) (fun _ _ => adj _ _)
  have l := (p.copy_length q eq).trans hp.length_eq
  unfold order at n
  refine ⟨a,q,q.reduced_cycle (ends := H.ends) (fun _ _ _ h => h)
    (eq.symm ▸ hp.1.2.1) (by omega) (by omega),?_⟩
  intro v;rw [eq];exact hp.2 v

theorem cut_added_edge (h : G.NonHamiltonian) (ham : (G.addEdge x y).Hamiltonian) :
    Chain.HamiltonPath G.step x y := by
  obtain ⟨u,p,hp⟩ := ham
  have step : ∀ ⦃e a b⦄, (G.addEdge x y).step (some e) a b → G.step e a b :=
    fun _ _ _ s => s
  have used : none ∈ p.edges := by
    by_contra no
    obtain ⟨q,v,es⟩ := p.without_extra step no
    have le := p.copy_length q v
    exact h ⟨u,q,⟨le.symm ▸ hp.1.1,v.symm ▸ hp.1.2.1,
      List.Nodup.of_map some (es.symm ▸ hp.1.2.2)⟩,fun a => v.symm ▸ hp.2 a⟩
  obtain ⟨a,b,he,r,nd,all,no⟩ := Chain.cut_hamilton hp used
  obtain ⟨q,v,_⟩ := r.without_extra step no
  have simple : q.Simple := by rw [Chain.Simple,v];exact nd
  have cover (z : V) : z ∈ q.vertices := by rw [v];exact all z
  rcases Sym2.eq_iff.mp (show s(x,y) = s(a,b) from he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let d := q.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))
    have s : d.Simple := by
      unfold d
      rw [Chain.Simple,Chain.reverse_vertices,List.nodup_reverse]
      exact simple
    refine ⟨d,⟨d.simple_path (ends := G.ends) (fun _ _ _ h => h) s,?_⟩,s⟩
    intro z
    unfold d
    rw [Chain.reverse_vertices,List.mem_reverse]
    exact cover z
  exact ⟨q,⟨q.simple_path (ends := G.ends) (fun _ _ _ h => h) simple,cover⟩,simple⟩

variable [Fintype E] [DecidableEq V]
open scoped Classical

theorem rotate_span (s : G.Simple) (n : 3 ≤ G.order) (high : G.order ≤ G.degree x + G.degree y)
    (p : G.Walk x y) (nd : p.Simple) (all : ∀ v, v ∈ p.vertices) : G.Hamiltonian := by
  have hm := p.max_of_cover nd all
  have len : p.length+1 = G.order := p.span_length nd all
  obtain ⟨a,b⟩ := G.endpoint_sets s p hm
  have le := G.endpoint_union s p hm
  have overlap : ¬ Disjoint (G.firstSet p) (G.lastSet y) := by
    intro dis
    rw [card_union_of_disjoint dis,a,b] at le
    omega
  obtain ⟨z,hz,hzy⟩ := not_disjoint_iff.mp overlap
  obtain ⟨w,xw,l,r,eq⟩ := p.predecessors_split (G.Adj x) hz
  obtain ⟨e,he⟩ := G.adj_symm (mem_filter.mp hzy).2
  let q := l.append (.cons e he (r.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))))
  have perm : q.vertices.Perm p.vertices := by
    unfold q
    rw [Chain.splice_vertices,Chain.reverse_vertices,eq]
    exact List.Perm.append (.refl _) (List.reverse_perm _)
  exact G.close_span n q (perm.nodup_iff.mpr nd) (fun v => perm.mem_iff.mpr (all v)) (G.adj_symm xw)

theorem add_edge_hamilton_iff (s : G.Simple) (n : 3 ≤ G.order)
    (high : G.order ≤ G.degree x + G.degree y) :
    (G.addEdge x y).Hamiltonian ↔ G.Hamiltonian := by
  constructor
  · intro h
    by_contra no
    obtain ⟨p,⟨_,all⟩,nd⟩ := G.cut_added_edge no h
    exact no (G.rotate_span s n high p nd all)
  exact G.transfer_hamilton n (fun _ _ ⟨e,a⟩ => ⟨some e,a⟩)

end UGraph
end Xu
