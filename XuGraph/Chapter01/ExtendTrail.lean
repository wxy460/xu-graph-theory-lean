import XuGraph.Chapter01.EulerCut

namespace Xu
open Finset
variable {V E : Type*} {x y z w : V} {R : E → V → V → Prop}

namespace Chain

theorem closed_incident (p : Chain R x x) (pos : 0 < p.length) (m : y ∈ p.vertices) :
    ∃ e ∈ p.edges, ∃ v, R e y v := by
  obtain ⟨q,perm,_⟩ := p.rotate_loop m
  have n := perm.length_eq
  cases q with
  | nil => simp [length,← n,edges] at pos
  | cons e h _ => exact ⟨e,perm.mem_iff.mp List.mem_cons_self,_,h⟩

theorem stuck_terminal {p : Chain R x y} (st : p.Stuck) (q : Chain R y z)
    (euler : (p.append q).Euler) : ∀ e, e ∈ p.edges := by
  cases q with
  | nil =>
    have h := euler.2.1
    simp only [append_edges,edges,List.append_nil] at h
    exact h
  | cons e h q =>
    have t := euler.1
    rw [Trail,append_edges,List.nodup_append] at t
    exact (t.2.2 _ (st h) e List.mem_cons_self rfl).elim

theorem append_assoc (p : Chain R x y) (q : Chain R y z) (r : Chain R z w) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e step _ ih => exact congrArg (cons e step) (ih q)

theorem extend_avoiding [Fintype E] (ban : List E) (p : Chain R x y)
    (nd : (ban ++ p.edges).Nodup) :
    ∃ z, ∃ q : Chain R y z, (ban ++ (p.append q).edges).Nodup ∧
      ∀ ⦃e a⦄, R e z a → e ∈ ban ++ (p.append q).edges := by
  classical
  let S := (range (Fintype.card E + 1)).filter
    (fun n => ∃ z, ∃ q : Chain R y z, (ban ++ (p.append q).edges).Nodup ∧ q.length = n)
  have mem {z} (q : Chain R y z) (h : (ban ++ (p.append q).edges).Nodup) : q.length ∈ S := by
    have tr := (List.nodup_append.mp h).2.1
    rw [append_edges,List.nodup_append] at tr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (tr.2.1.length_le_card)),z,q,h,rfl⟩
  obtain ⟨n,m,top⟩ := S.exists_max_image id
    ⟨_,mem (.nil _) (by rw [append_edges,edges,List.append_nil];exact nd)⟩
  obtain ⟨z,q,h,rfl⟩ := (mem_filter.mp m).2
  refine ⟨z,q,h,?_⟩
  intro e a s
  by_contra no
  have nd' : (ban ++ (p.append (q.snoc e s)).edges).Nodup := by
    rw [snoc,← append_assoc,append_edges,← List.append_assoc,List.nodup_append]
    exact ⟨h,List.nodup_singleton _,fun _ m _ b eq =>
      no ((eq.trans (List.mem_singleton.mp b)) ▸ m)⟩
  have le : (q.snoc e s).length ≤ q.length := top _ (mem _ nd')
  rw [snoc,append_length] at le
  exact Nat.not_succ_le_self _ le

end Chain

namespace UGraph
variable (G : UGraph V E)

def ExtendsAt (x : V) := ∀ ⦃y⦄ (p : G.Walk x y), p.Trail →
  ∃ q : G.Walk y x, (p.append q).Euler

def AcyclicWithout (x : V) := ∀ ⦃v⦄ (p : G.Walk v v), p.IsCycle → x ∈ p.vertices

variable [Fintype E] [DecidableEq V]

theorem closes_outside (even : G.EvenGraph) (c : G.Walk w w) (p : G.Walk x y)
    (nd : (c.edges ++ p.edges).Nodup)
    (st : ∀ ⦃e a⦄, G.step e y a → e ∈ c.edges ++ p.edges) : x = y := by
  classical
  let f := fun e => multiplicity y (G.ends e)
  have out : ∀ e, e ∉ c.edges ++ p.edges → f e = 0 := by
    intro e no
    obtain ⟨⟨a,b⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
    have ay : a ≠ y := fun k => no (st (a := b) (k ▸ eq.symm))
    have by' : b ≠ y := fun k => no (st (a := a) (k ▸ eq.symm.trans Sym2.eq_swap))
    simp [f,← eq,multiplicity,ay,by']
  have eq : c.edgeSum f + p.edgeSum f = G.degree y := by
    rw [Chain.edgeSum,Chain.edgeSum,← List.sum_append,← List.map_append,
      ← List.sum_toFinset f nd]
    exact sum_subset (subset_univ _) fun e _ n => out e fun m => n (List.mem_toFinset.mpr m)
  have par := even y
  rw [← eq,Nat.even_add] at par
  exact ((G.walk_parity p y).mp (par.mp ((G.walk_parity c y).mpr Iff.rfl))).mpr rfl

theorem avoiding_cycle_obstruction (even : G.EvenGraph) (ext : G.ExtendsAt x) :
    G.AcyclicWithout x := by
  intro v c hc
  by_contra no
  obtain ⟨y,p,nd,st⟩ := Chain.extend_avoiding c.edges (.nil x : G.Walk x x)
    (by rw [Chain.edges,List.append_nil];exact hc.2.2)
  change (c.edges ++ p.edges).Nodup at nd
  change ∀ ⦃e a⦄, G.step e y a → e ∈ c.edges ++ p.edges at st
  obtain rfl := G.closes_outside even c p nd st
  have stop : p.Stuck := by
    intro e a he
    exact (List.mem_append.mp (st he)).resolve_left (fun m => no
      (c.vertex_of_edge (ends := G.ends) (fun _ _ _ h => h) m (by rw [he];simp)))
  obtain ⟨q,full⟩ := ext p (List.nodup_append.mp nd).2.1
  obtain ⟨e,m,_⟩ := c.closed_incident hc.1 c.start_mem
  exact (List.nodup_append.mp nd).2.2 e m e (Chain.stuck_terminal stop q full e) rfl

theorem remaining_cycle (even : G.EvenGraph) (p : G.Walk x x) (tr : p.Trail)
    {e : E} (no : e ∉ p.edges) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ e ∈ c.edges ∧ p.edges.Disjoint c.edges := by
  obtain ⟨⟨u,v⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
  let a : G.Walk u v := .cons e eq.symm (.nil _)
  have start : (p.edges ++ a.edges).Nodup := List.nodup_append.mpr
    ⟨tr,List.nodup_singleton _,fun _ m _ b k => no ((k.trans (List.mem_singleton.mp b)) ▸ m)⟩
  obtain ⟨z,q,nd,st⟩ := Chain.extend_avoiding p.edges a start
  obtain rfl := G.closes_outside even p (a.append q) nd st
  obtain ⟨L,red,perm⟩ := (a.append q).decompose
  obtain ⟨_,nt,dis⟩ := List.nodup_append.mp nd
  have inside : e ∈ (a.append q).edges := List.mem_cons_self
  obtain ⟨c,m,ec⟩ := List.mem_flatMap.mp (perm.mem_iff.mp inside)
  have nc := (List.nodup_flatMap.mp (perm.nodup_iff.mp nt)).1 c m
  refine ⟨_,c.walk,⟨(red c m).1,(red c m).2,nc⟩,ec,?_⟩
  intro i mi mj
  exact dis i mi i (perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨c,m,mj⟩)) rfl

theorem extends_iff (euler : G.Eulerian) (x : V) :
    G.ExtendsAt x ↔ G.AcyclicWithout x := by
  obtain ⟨con,even⟩ := G.euler_iff.mp euler
  refine ⟨G.avoiding_cycle_obstruction even,?_⟩
  intro ac y p tr
  obtain ⟨z,q,nd,st⟩ := p.extend_avoiding [] tr
  have t : (p.append q).Trail := nd
  have stop : (p.append q).Stuck := st
  obtain rfl := G.even_stuck even _ t stop
  have all (e : E) : e ∈ (p.append q).edges := by
    by_contra no
    obtain ⟨v,c,h,_,dis⟩ := G.remaining_cycle even _ t no
    obtain ⟨i,m,a,step⟩ := c.closed_incident h.1 (ac c h)
    exact dis (stop step) m
  refine ⟨q,t,all,?_⟩
  intro v
  have r := con x v
  cases r with
  | refl => exact (p.append q).start_mem
  | tail _ h =>
    obtain ⟨e,he⟩ := h
    exact (p.append q).vertex_of_edge (ends := G.ends) (fun _ _ _ h => h)
      (all e) (by rw [he];simp)

end UGraph
end Xu
