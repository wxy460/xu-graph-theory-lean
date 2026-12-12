import XuGraph.Chapter01.HamiltonEdge
import XuGraph.Chapter01.DegreeSequence

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V}

theorem Chain.MaximalLength.perm {p : Chain R x y} (hm : p.MaximalLength)
    {a b : V} {q : Chain R a b} (perm : q.vertices.Perm p.vertices) : q.MaximalLength := by
  have len := perm.length_eq
  rw [q.length_vertices,p.length_vertices] at len
  exact ⟨perm.nodup_iff.mpr hm.1,fun u v r h => (hm.2 r h).trans (Nat.succ.inj len).ge⟩

theorem Chain.Hamiltonian.path {ends : E → Sym2 V} (h : Chain.Hamiltonian R)
    (ok : Chain.Compatible R ends) : ∃ a b, Chain.HamiltonPath R a b := by
  obtain ⟨a,p,cy⟩ := h
  cases p with
  | nil => exact (Nat.lt_irrefl 0 cy.1.1).elim
  | @cons a b _ e s p =>
    have nd : p.Simple := cy.1.2.1
    exact ⟨b,a,p,⟨p.simple_path ok nd,fun v => cy.1.mem_tail (cy.2 v)⟩,nd⟩

namespace UGraph
variable (G : UGraph V E) [Fintype V]

theorem closing_maximum (c : G.Connected) (n : 3 ≤ G.order) (p : G.Walk x y)
    (hm : p.MaximalLength) (edge : G.Adj y x) : G.Hamiltonian := by
  apply G.close_span n p hm.1 _ edge
  intro w
  by_contra out
  obtain ⟨e,u,hu,v,hv,he⟩ := G.connected_iff_cut.mp c {z | z ∈ p.vertices}
    ⟨x,p.start_mem⟩ ⟨w,out⟩
  obtain ⟨d,a⟩ := edge
  obtain ⟨t,q,perm⟩ := p.rotate (e := d) a (z := u) hu
  exact hv (perm.mem_iff.mp (q.prev_mem (hm.perm perm) (e := e) (he.trans (Sym2.eq_swap ..))))

variable [DecidableEq V] [Fintype E]
open scoped Classical

theorem longest_end_bound (s : G.Simple) (c : G.Connected) (n : 3 ≤ G.order)
    (no : G.NonHamiltonian) (p : G.Walk x y) (hm : p.MaximalLength) :
    x ≠ y ∧ ¬G.Adj x y ∧ G.degree x + G.degree y ≤ p.length := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide) n)
  obtain ⟨z,hz⟩ := exists_ne x
  obtain ⟨w,⟨e,a⟩,_⟩ := G.neighbor_without (x := x) c ⟨z,hz⟩
  have pos : 0 < p.length := hm.2 (.cons e a (.nil w.val))
    (List.nodup_cons.mpr ⟨by simpa [Chain.vertices] using Ne.symm w.property,
      List.nodup_singleton _⟩)
  refine ⟨p.simple_endpoints hm.1 pos,fun h => no (G.closing_maximum c n p hm (G.adj_symm h)),?_⟩
  obtain ⟨a,b⟩ := G.endpoint_sets s p hm
  have le := G.endpoint_union s p hm
  by_cases dis : Disjoint (G.firstSet p) (G.lastSet y)
  · rwa [card_union_of_disjoint dis,a,b] at le
  obtain ⟨u,hu,huy⟩ := not_disjoint_iff.mp dis
  obtain ⟨v,xv,l,r,eq⟩ := p.predecessors_split (G.Adj x) hu
  obtain ⟨d,hd⟩ := G.adj_symm (mem_filter.mp huy).2
  let q := l.append (.cons d hd (r.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))))
  have perm : q.vertices.Perm p.vertices := by
    unfold q
    rw [Chain.splice_vertices,Chain.reverse_vertices,eq]
    exact List.Perm.append (.refl _) (List.reverse_perm _)
  exact (no (G.closing_maximum c n q (hm.perm perm) (G.adj_symm xv))).elim

theorem nonhamiltonian_long_path (s : G.Simple) (c : G.Connected) (n : 3 ≤ G.order)
    (no : G.NonHamiltonian) {k : ℕ} (bound : ∀ x y, x ≠ y → ¬G.Adj x y →
      k ≤ G.degree x + G.degree y) :
    ∃ x y, ∃ p : G.Walk x y, p.Path ∧ p.Simple ∧ k ≤ p.length := by
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices G.step
  obtain ⟨ne,missing,le⟩ := G.longest_end_bound s c n no p hm
  exact ⟨x,y,p,p.simple_path (ends := G.ends) (fun _ _ _ r => r) hm.1,hm.1,
    (bound x y ne missing).trans le⟩

theorem traceable_connected (s : G.Simple) (bound : ∀ x y, x ≠ y → ¬G.Adj x y →
    G.order - 1 ≤ G.degree x + G.degree y) : G.Connected := by
  by_contra bad
  obtain ⟨y⟩ := G.vertices
  obtain ⟨S,⟨x,hx⟩,hy,no⟩ := G.no_cross bad y
  have no' : ¬(G.cut Sᶜ).Nonempty := by
    rintro ⟨a,u,hu,v,hv,r⟩
    exact no ⟨a,v,not_not.mp hv,u,hu,r.trans (Sym2.eq_swap ..)⟩
  have a := G.degree_in_side s no hx
  have b := G.degree_in_side s no' (show y ∈ Sᶜ from hy)
  have sum : S.ncard + Sᶜ.ncard = G.order := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card];rfl
  have high := bound x y (fun e => hy (e ▸ hx)) (fun ⟨e,m⟩ => no ⟨e,x,hx,y,hy,m⟩)
  omega

theorem degree_sum_path (s : G.Simple) (n : 3 ≤ G.order)
    (bound : ∀ x y, x ≠ y → ¬G.Adj x y → G.order - 1 ≤ G.degree x + G.degree y) :
    ∃ x y, Chain.HamiltonPath G.step x y := by
  by_cases h : G.Hamiltonian
  · exact h.path (ends := G.ends) (fun _ _ _ r => r)
  obtain ⟨x,y,p,path,nd,le⟩ :=
    G.nonhamiltonian_long_path s (G.traceable_connected s bound) n h bound
  refine ⟨x,y,p,⟨path,fun v => List.mem_toFinset.mp ?_⟩,nd⟩
  have full : p.vertices.toFinset = univ := eq_univ_of_card _ (by
    have len := card_le_univ p.vertices.toFinset
    rw [p.support_size nd] at len ⊢
    unfold order at le
    omega)
  rw [full];exact mem_univ v

def triplePath : UGraph (Fin 3) (Fin 6) :=
  ⟨inferInstance,fun e => if e.val < 3 then s(0,1) else s(1,2)⟩

theorem triplePath_connected : triplePath.Connected := by
  have h (x : Fin 3) : Relation.ReflTransGen triplePath.Adj x 1 := by
    fin_cases x
    · exact .single ⟨0,rfl⟩
    · exact .refl
    exact .single (triplePath.adj_symm ⟨3,rfl⟩)
  exact fun x y => (h x).trans (Relation.ReflTransGen.symmetric (fun _ _ => triplePath.adj_symm) (h y))

theorem triplePath_nonhamiltonian : triplePath.NonHamiltonian := by
  apply triplePath.odd_bipartite _ ⟨1,rfl⟩
  refine ⟨fun i => decide (i = 1),?_,?_⟩
  · intro b;cases b
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  rintro x y ⟨e,h⟩
  have eq : (if e.val < 3 then s(0,1) else s(1,2)) = s(x,y) := h
  split at eq <;> rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem triplePath_counter : triplePath.order = 3 ∧ triplePath.Connected ∧
    triplePath.NonHamiltonian ∧
    (∀ x y, x ≠ y → ¬triplePath.Adj x y → 6 ≤ triplePath.degree x + triplePath.degree y) ∧
    ∀ x y, ∀ p : triplePath.Walk x y, p.Path → p.length < 6 := by
  refine ⟨by decide,triplePath_connected,triplePath_nonhamiltonian,?_,?_⟩
  · have d : ∀ x, 3 ≤ triplePath.degree x := by decide +kernel
    exact fun x y _ _ => Nat.add_le_add (d x) (d y)
  intro x y p hp
  have le := List.Nodup.length_le_card hp.2
  rw [Chain.interior,List.length_dropLast,List.length_tail,p.length_vertices,Fintype.card_fin] at le
  omega

end UGraph
end Xu
