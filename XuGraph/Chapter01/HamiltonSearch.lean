import XuGraph.Chapter01.HamiltonOre

namespace Xu.Hamilton
open Finset SimpleGraph UGraph
variable {V E : Type*} [DecidableEq V] {R : E → V → V → Prop}

def search (neighbors : V → List V) (t : V) : ℕ → V → List V → Bool
  | 0,a,_ => decide (a = t)
  | k+1,a,seen => (neighbors a).any (fun b =>
      decide (b ∉ seen) && search neighbors t k b (b :: seen))

theorem search_iff {neighbors : V → List V}
    (ok : ∀ a b, b ∈ neighbors a ↔ ∃ e, R e a b) (t : V) (k : ℕ) (a : V) (seen : List V) :
    search neighbors t k a seen = true ↔ ∃ p : Chain R a t,
      p.length = k ∧ p.vertices.tail.Nodup ∧ p.vertices.tail.Disjoint seen := by
  induction k generalizing a seen with
  | zero =>
    simp only [search,decide_eq_true_eq]
    constructor
    · rintro rfl;exact ⟨.nil _,rfl,.nil,by simp [Chain.vertices]⟩
    rintro ⟨p,l,_,_⟩
    exact p.zero_endpoints l
  | succ k ih =>
    simp only [search,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,ok,ih]
    constructor
    · rintro ⟨b,⟨e,h⟩,fresh,q,l,nd,dis⟩
      refine ⟨.cons e h q,congrArg Nat.succ l,?_,?_⟩
      · rw [Chain.vertices,List.tail_cons,q.first_tail,List.nodup_cons]
        exact ⟨fun m => dis m List.mem_cons_self,nd⟩
      rw [Chain.vertices,List.tail_cons,q.first_tail]
      intro v m n
      rcases List.mem_cons.mp m with rfl|m
      · exact fresh n
      exact dis m (List.mem_cons_of_mem _ n)
    rintro ⟨p,l,nd,dis⟩
    cases p with
    | nil => cases l
    | @cons a b t e h q =>
      change q.vertices.Nodup at nd
      change q.vertices.Disjoint seen at dis
      rw [q.first_tail,List.nodup_cons] at nd
      refine ⟨b,⟨e,h⟩,fun m => dis q.start_mem m,q,Nat.succ.inj l,nd.2,?_⟩
      intro v m n
      rcases List.mem_cons.mp n with rfl|n
      · exact nd.1 m
      exact dis (List.mem_of_mem_tail m) n

variable [Fintype V] {neighbors : V → List V} {G : UGraph V E}

theorem cycle_search (n : 3 ≤ G.order) (ok : ∀ a b, b ∈ neighbors a ↔ G.Adj a b) (a : V) :
    search neighbors a (Fintype.card V) a [] = true ↔ G.Hamiltonian := by
  rw [search_iff (R := G.step) ok]
  constructor
  · rintro ⟨p,l,nd,_⟩
    unfold UGraph.order at n
    exact Chain.hamiltonian_iff.mpr ⟨a,p,p.reduced_cycle (ends := G.ends) (fun _ _ _ h => h) nd
      (by omega) (by omega),l⟩
  intro h
  obtain ⟨p,m⟩ := h.at_vertex a
  exact ⟨p,m.length_eq,m.1.2.1,by simp⟩

theorem path_search (ok : ∀ a b, b ∈ neighbors a ↔ G.Adj a b) (a b : V) :
    search neighbors b (Fintype.card V - 1) a [a] = true ↔ Chain.HamiltonPath G.step a b := by
  rw [search_iff (R := G.step) ok]
  constructor
  · rintro ⟨p,l,nd,dis⟩
    have s : p.Simple := by
      rw [Chain.Simple,p.first_tail,List.nodup_cons]
      exact ⟨fun m => dis m List.mem_cons_self,nd⟩
    haveI := G.vertices
    have full : p.vertices.toFinset = univ := eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup s,p.length_vertices,l,Nat.sub_add_cancel Fintype.card_pos])
    exact ⟨p,⟨p.simple_path (ends := G.ends) (fun _ _ _ h => h) s,
      fun v => List.mem_toFinset.mp (by rw [full];exact mem_univ _)⟩,s⟩
  rintro ⟨p,⟨_,all⟩,s⟩
  have eq := p.span_length s all
  rw [Chain.Simple,p.first_tail,List.nodup_cons] at s
  refine ⟨p,by omega,s.2,?_⟩
  intro v m n
  exact s.1 (List.mem_singleton.mp n ▸ m)

variable [Nonempty V]

theorem maximal_by_search {H : SimpleGraph V} (n : 3 ≤ Fintype.card V)
    (ok : ∀ a b, b ∈ neighbors a ↔ H.Adj a b) (a : V)
    (miss : search neighbors a (Fintype.card V) a [] = false)
    (paths : ∀ u v, u ≠ v → v ∉ neighbors u →
      search neighbors v (Fintype.card V - 1) u [u] = true) : MaximalNonHamiltonian H := by
  have eq (u v : V) := (ok u v).trans (asGraph_adj H u v).symm
  refine ⟨fun h => Bool.noConfusion (miss.symm.trans ((cycle_search n eq a).mpr h)),?_⟩
  intro u v ne no
  obtain ⟨p,⟨_,all⟩,nd⟩ := (path_search eq u v).mp (paths u v ne (mt (ok u v).mp no))
  let K := H ⊔ edge u v
  have transfer : ∀ ⦃a b⦄, (asGraph H).Adj a b → (asGraph K).Adj a b := by
    intro i j m
    exact (asGraph_adj K i j).mpr (.inl ((asGraph_adj H i j).mp m))
  obtain ⟨q,m⟩ := p.copy_vertices (S := (asGraph K).step) transfer
  exact (asGraph K).close_span n q (by rw [Chain.Simple,m];exact nd) (fun i => by rw [m];exact all i)
    ((asGraph_adj K v u).mpr (.inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,ne.symm⟩)))

end Xu.Hamilton
