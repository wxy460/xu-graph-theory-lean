import XuGraph.Chapter01.EndVertices

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y z w : V}

namespace Chain

theorem splice_vertices (p : Chain R x y) (q : Chain R z w) {e : E} (a : R e y z) :
    (p.append (.cons e a q)).vertices = p.vertices ++ q.vertices := by
  induction p with
  | nil => rfl
  | cons _ _ p ih => exact congrArg (List.cons _) (ih a)

theorem split_before (p : Chain R x y) (hz : z ∈ p.vertices) (ne : z ≠ x) :
    ∃ a, ∃ l : Chain R x a, ∃ r : Chain R z y, p.vertices = l.vertices ++ r.vertices := by
  induction p with
  | nil => exact (ne (List.mem_singleton.mp hz)).elim
  | @cons a b c e h p ih =>
    by_cases eq : z = b
    · subst z; exact ⟨a,.nil _,p,rfl⟩
    obtain ⟨u,l,r,hl⟩ := ih ((List.mem_cons.mp hz).resolve_left ne) eq
    exact ⟨u, .cons e h l,r,congrArg (List.cons _) hl⟩

theorem rotate (p : Chain R x y) {e : E} (close : R e y x) (hz : z ∈ p.vertices) :
    ∃ a, ∃ q : Chain R z a, q.vertices.Perm p.vertices := by
  by_cases eq : z = x
  · subst z; exact ⟨y,p,.refl _⟩
  obtain ⟨a,l,r,hl⟩ := p.split_before hz eq
  refine ⟨a,r.append (.cons e close l),?_⟩
  rw [splice_vertices,hl]
  exact List.perm_append_comm

variable [DecidableEq V] (f : V → Prop) [DecidablePred f]

def predecessors : {a b : V} → Chain R a b → Finset V
  | _, _, .nil _ => ∅
  | a, _, @cons _ _ _ _ b _ _ _ p =>
    if f b then insert a (predecessors p) else predecessors p

theorem predecessors_sub (p : Chain R x y) :
    p.predecessors f ⊆ p.vertices.toFinset := by
  induction p with
  | nil => exact empty_subset _
  | cons e h p ih =>
    rw [predecessors,vertices,List.toFinset_cons]
    split
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

theorem predecessors_split (p : Chain R x y) (hz : z ∈ p.predecessors f) :
    ∃ b, f b ∧ ∃ l : Chain R x z, ∃ r : Chain R b y,
      p.vertices = l.vertices ++ r.vertices := by
  induction p with
  | nil => simp [predecessors] at hz
  | @cons a b c e h p ih =>
    by_cases fresh : f b ∧ z = a
    · obtain ⟨fb,rfl⟩ := fresh
      exact ⟨b,fb,.nil _,p,rfl⟩
    have later : z ∈ p.predecessors f := by
      rw [predecessors] at hz
      split at hz
      next fb => exact (mem_insert.mp hz).resolve_left (fun eq => fresh ⟨fb,eq⟩)
      next => exact hz
    obtain ⟨u,fu,l,r,hl⟩ := ih later
    exact ⟨u,fu,.cons e h l,r,congrArg (List.cons _) hl⟩

theorem last_not_predecessor (p : Chain R x y) (nd : p.Simple) :
    y ∉ p.predecessors f := by
  intro hy
  obtain ⟨b,_,l,r,hl⟩ := p.predecessors_split f hy
  rw [Simple,hl] at nd
  exact nd.disjoint l.end_mem r.end_mem

theorem predecessors_count (p : Chain R x y) (nd : p.Simple) :
    #(p.predecessors f) + (if f x then 1 else 0) = #(p.vertices.toFinset.filter f) := by
  induction p with
  | nil a =>
    rw [card_filter]; simp [-sum_boole,predecessors,vertices]
  | @cons a b c e h p ih =>
    obtain ⟨no,ndp⟩ := List.nodup_cons.mp nd
    have absent : a ∉ p.vertices.toFinset := by simpa using no
    have left : a ∉ p.predecessors f := fun hm => absent (p.predecessors_sub f hm)
    have right : a ∉ p.vertices.toFinset.filter f := fun hm => absent (mem_filter.mp hm).1
    have eq := ih ndp
    rw [predecessors,vertices,List.toFinset_cons,filter_insert]
    by_cases ha : f a <;> by_cases hb : f b <;>
      simp only [ha,hb,if_true,if_false,card_insert_of_notMem left,card_insert_of_notMem right] at * <;>
      omega

end Chain

namespace UGraph
variable (G : UGraph V E)

theorem simple_rotation (p : G.Walk x y) (hm : p.MaximalLength)
    (z w : V) (a : G.Adj z y) (b : G.Adj x w)
    (l : G.Walk x z) (r : G.Walk w y) (eq : p.vertices = l.vertices ++ r.vertices)
    (u : V) (hu : u ∈ p.vertices) : ∃ v, ∃ q : G.Walk u v, q.MaximalLength ∧ q.vertices.Perm p.vertices := by
  obtain ⟨e,he⟩ := a
  obtain ⟨d,hd⟩ := G.adj_symm b
  let rev := r.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))
  let q : G.Walk x w := l.append (.cons e he rev)
  have perm : q.vertices.Perm p.vertices := by
    unfold q rev
    rw [Chain.splice_vertices,Chain.reverse_vertices,eq]
    exact List.Perm.append (.refl _) (List.reverse_perm _)
  obtain ⟨v,t,pt⟩ := q.rotate (e := d) hd (perm.mem_iff.mpr hu)
  have all := pt.trans perm
  refine ⟨v,t,⟨all.nodup_iff.mpr hm.1,fun s v f nf => ?_⟩,all⟩
  have le := hm.2 f nf
  have len := all.length_eq
  rw [Chain.length_vertices,Chain.length_vertices] at len
  omega

variable [Fintype V] [DecidableEq V]
open scoped Classical

noncomputable def firstSet (p : G.Walk x y) := p.predecessors (G.Adj x)

noncomputable def lastSet (y : V) := univ.filter (G.Adj y)

theorem lastSet_sub (p : G.Walk x y) (hm : p.MaximalLength) :
    G.lastSet y ⊆ p.vertices.toFinset := by
  intro v hv
  obtain ⟨e,r⟩ := (mem_filter.mp hv).2
  exact List.mem_toFinset.mpr (p.next_mem hm r)

variable [Fintype E]

theorem lastSet_card (h : G.Simple) (v : V) : #(G.lastSet v) = G.degree v := by
  rw [G.simple_degree h,← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  rfl

theorem endpoint_sets (h : G.Simple) (p : G.Walk x y) (hm : p.MaximalLength) :
    #(G.firstSet p) = G.degree x ∧ #(G.lastSet y) = G.degree y := by
  refine ⟨?_,G.lastSet_card h y⟩
  have ne : ¬G.Adj x x := (G.toSimpleGraph h).loopless.irrefl x
  have eq := p.predecessors_count (G.Adj x) hm.1
  have same : p.vertices.toFinset.filter (G.Adj x) = G.lastSet x := by
    ext v
    simp only [lastSet,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro hv
    obtain ⟨e,r⟩ := G.adj_symm hv
    exact List.mem_toFinset.mpr (p.prev_mem hm r)
  rw [if_neg ne,Nat.add_zero,same,G.lastSet_card h] at eq
  exact eq

theorem omitted_initial_index (h : G.Simple) (p : G.Walk x y) (hm : p.MaximalLength)
    (pos : 0 < p.length) :
    #((G.firstSet p).erase x) + 1 = G.degree x ∧ #((G.firstSet p).erase x) ≠ G.degree x := by
  have fst : x ∈ G.firstSet p := by
    cases p with
    | nil => exact False.elim ((lt_irrefl 0) pos)
    | @cons a b c e step p =>
      have adj : G.Adj x b := ⟨e,step⟩
      simp [firstSet,Chain.predecessors,adj]
  have eq := (card_erase_add_one fst).trans (G.endpoint_sets h p hm).1
  exact ⟨eq,by omega⟩

omit [Fintype E] in
theorem endpoint_union (h : G.Simple) (p : G.Walk x y) (hm : p.MaximalLength) :
    #(G.firstSet p ∪ G.lastSet y) ≤ p.length := by
  have sub : G.firstSet p ∪ G.lastSet y ⊆ p.vertices.toFinset.erase y := by
    refine union_subset (fun z hz => mem_erase.mpr ⟨?_,p.predecessors_sub _ hz⟩)
      (fun z hz => mem_erase.mpr ⟨?_,G.lastSet_sub p hm hz⟩)
    · intro eq; subst z
      exact p.last_not_predecessor _ hm.1 hz
    · intro eq; subst z
      exact (G.toSimpleGraph h).loopless.irrefl y (mem_filter.mp hz).2
  have le := card_le_card sub
  rwa [card_erase_of_mem (List.mem_toFinset.mpr p.end_mem),p.support_size hm.1,
    Nat.add_sub_cancel] at le

theorem double_min_path (h : G.Simple) (hc : G.Connected) (hn : 2 * G.minDegree < G.order) :
    ∃ x y, ∃ p : G.Walk x y, p.Path ∧ p.Simple ∧ 2 * G.minDegree ≤ p.length := by
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices (fun e a b => G.ends e = s(a,b))
  refine ⟨x,y,p,Chain.simple_path (ends := G.ends) (fun _ _ _ r => r) p hm.1, hm.1, ?_⟩
  by_contra! short
  obtain ⟨a,b⟩ := G.endpoint_sets h p hm
  have bound := G.endpoint_union h p hm
  have dx : G.minDegree ≤ G.degree x := inf'_le _ (mem_univ _)
  have dy : G.minDegree ≤ G.degree y := inf'_le _ (mem_univ _)
  have overlap : ¬ Disjoint (G.firstSet p) (G.lastSet y) := by
    intro dis
    rw [card_union_of_disjoint dis,a,b] at bound
    omega
  obtain ⟨z,hz,hzy⟩ := not_disjoint_iff.mp overlap
  obtain ⟨w,xw,l,r,eq⟩ := p.predecessors_split (G.Adj x) hz
  have small : #p.vertices.toFinset < Fintype.card V := by
    rw [p.support_size hm.1]
    exact lt_of_le_of_lt short hn
  have out : (↑p.vertices.toFinset : Set V)ᶜ.Nonempty := by
    obtain ⟨u,_,hu⟩ := ssubset_iff_of_subset (subset_univ p.vertices.toFinset) |>.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,(card_lt_iff_ne_univ _).mp small⟩)
    exact ⟨u,hu⟩
  obtain ⟨e,u,hu,v,hv,he⟩ := G.connected_iff_cut.mp hc p.vertices.toFinset
    ⟨x,List.mem_toFinset.mpr p.start_mem⟩ out
  obtain ⟨t,q,maxq,perm⟩ := G.simple_rotation p hm z w (G.adj_symm (mem_filter.mp hzy).2)
    xw l r eq u (List.mem_toFinset.mp hu)
  exact hv (List.mem_toFinset.mpr (perm.mem_iff.mp (q.prev_mem maxq (e := e)
    (he.trans (Sym2.eq_swap ..)))))

end UGraph
end Xu
