import XuGraph.Chapter02.Prim
import XuGraph.Chapter02.RootedDistances

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] (D : DGraph V E)
  (es : List E) (r : V) {F : Finset E} {s : PrimState V E} {a : E} {n : ℕ}

def available (S : Finset V) := es.filter fun e => decide (D.tail e ∈ S ∧ D.head e ∉ S)

def grow (s : PrimState V E) (e : E) : PrimState V E :=
  ⟨insert (D.head e) s.seen,insert e s.chosen⟩

def branches : ℕ → List (PrimState V E)
  | 0 => [⟨{r},∅⟩]
  | k+1 => (branches k).flatMap fun t => (D.available es t.seen).map (D.grow t)

def RootedPartial (n : ℕ) (s : PrimState V E) :=
  s.seen.card = n+1 ∧ s.chosen.card = n ∧ r ∈ s.seen ∧
  (∀ e ∈ s.chosen, D.head e ∈ s.seen) ∧
  ∀ v ∈ s.seen, (D.onEdges s.chosen).Reaches r v

omit [DecidableEq E] in
theorem available_iff (all : ∀ e, e ∈ es) (S : Finset V) :
    a ∈ D.available es S ↔ D.Leaves S a := by
  simp [available,Leaves,all]

theorem branch_step (h : D.RootedPartial r n s) (q : D.Leaves s.seen a) :
    D.RootedPartial r (n+1) (D.grow s a) := by
  obtain ⟨nv,ne,m,t,b⟩ := h
  have l : D.tail a ∈ s.seen := q.1
  have z : D.head a ∉ s.seen := q.2
  have out : a ∉ s.chosen := fun u => z (t a u)
  have old (v) (p : v ∈ s.seen) : (D.onEdges (insert a s.chosen)).Reaches r v :=
    Relation.ReflTransGen.mono (r := (D.onEdges s.chosen).Arc)
      (p := (D.onEdges (insert a s.chosen)).Arc)
      (fun _ _ ⟨i,e⟩ => ⟨⟨i.val,mem_insert_of_mem i.property⟩,e⟩) (b _ p)
  unfold RootedPartial grow
  dsimp only
  refine ⟨by rw [card_insert_of_notMem z,nv],by rw [card_insert_of_notMem out,ne],
    mem_insert_of_mem m,?_,?_⟩
  · intro i u
    rcases mem_insert.mp u with rfl|v
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (t i v)
  intro v p
  rcases mem_insert.mp p with rfl|j
  · exact (old _ l).tail ⟨⟨a,mem_insert_self _ _⟩,rfl⟩
  exact old _ j

theorem branch_valid (m : s ∈ D.branches es r n) : D.RootedPartial r n s := by
  induction n generalizing s with
  | zero =>
    rw [branches,List.mem_singleton] at m
    subst s
    simp [RootedPartial]
    exact .refl
  | succ n ih =>
    rw [branches] at m
    obtain ⟨t,l,b⟩ := List.mem_flatMap.mp m
    obtain ⟨e,p,rfl⟩ := List.mem_map.mp b
    exact D.branch_step r (ih l) (by
      unfold Leaves
      simp only [SetLike.mem_coe]
      exact of_decide_eq_true (List.mem_filter.mp p).2)

variable [Fintype V]

theorem branch_complete (all : ∀ e, e ∈ es) (h : D.SpanningOutTree r F) (n : ℕ)
    (lt : n < D.order) : ∃ t ∈ D.branches es r n, t.chosen ⊆ F := by
  induction n with
  | zero => exact ⟨⟨{r},∅⟩,List.mem_singleton_self _,empty_subset _⟩
  | succ n ih =>
    obtain ⟨t,m,u⟩ := ih (by omega)
    obtain ⟨sz,_,root,_⟩ := D.branch_valid es r m
    have l : t.seen.card < (univ : Finset V).card := by rw [sz,card_univ];exact lt
    obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card l
    obtain ⟨a,p⟩ := ((D.onEdges F).reach_iff_cut _ _).mp (h.2 v) t.seen root out
    refine ⟨D.grow t a.val,?_,insert_subset a.property u⟩
    rw [branches]
    exact List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr
      ⟨a.val,(D.available_iff es all t.seen).mpr p,rfl⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem rooted_final (h : D.RootedPartial r (D.order-1) s) : D.SpanningOutTree r s.chosen := by
  haveI := D.vertices
  have p : 0 < D.order := Fintype.card_pos
  obtain ⟨sz,n,_,_,z⟩ := h
  rw [eq_univ_of_card _ (sz.trans (Nat.sub_add_cancel p))] at z
  let H := D.onEdges s.chosen
  have b (x) : H.related.r r x :=
    Relation.ReflTransGen.mono (r := H.Arc) (p := H.Adj) (fun _ _ m => Or.inl m)
      (z x (mem_univ _))
  have c : H.Connected := fun x y => H.related.trans (H.related.symm (b x)) (b y)
  refine ⟨H.underlying.tree_size.mpr ⟨H.connected_underlying.mp c,?_⟩,fun x => z x (mem_univ _)⟩
  rw [UGraph.size,Fintype.card_coe,n]
  exact Nat.sub_add_cancel p

def rootedChoices := (D.branches es r (D.order-1)).map PrimState.chosen

theorem rooted_choices_iff (all : ∀ e, e ∈ es) :
    F ∈ D.rootedChoices es r ↔ D.SpanningOutTree r F := by
  haveI := D.vertices
  have p : 0 < D.order := Fintype.card_pos
  constructor
  · intro m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    exact D.rooted_final r (D.branch_valid es r h)
  intro t
  obtain ⟨s,l,b⟩ := D.branch_complete es r all t _ (by omega : D.order-1 < D.order)
  have a := (D.branch_valid es r l).2.1
  have eq : F.card + 1 = D.order := D.underlying.spanning_tree_size t.1
  exact List.mem_map.mpr ⟨s,l,eq_of_subset_of_card_le b (by omega)⟩

variable [AddCommMonoid W] [LinearOrder W] (w : E → W)

def minimumBranch := (D.rootedChoices es r).argmin fun T => T.sum w

def MinimumOutTree (F : Finset E) :=
  D.SpanningOutTree r F ∧ ∀ T, D.SpanningOutTree r T → F.sum w ≤ T.sum w

theorem minimum_branch_correct (all : ∀ e, e ∈ es) (h : D.minimumBranch es r w = some F) :
    D.MinimumOutTree r w F := by
  have m := Option.mem_def.mpr h
  exact ⟨(D.rooted_choices_iff es r all).mp (List.argmin_mem m),
    fun _ t => List.le_of_mem_argmin ((D.rooted_choices_iff es r all).mpr t) m⟩

theorem minimum_branch_failure (all : ∀ e, e ∈ es) :
    D.minimumBranch es r w = none ↔ ¬∀ x, D.Reaches r x := by
  rw [minimumBranch,List.argmin_eq_none,← D.spanning_out_iff]
  simp only [← D.rooted_choices_iff es r all]
  cases D.rootedChoices es r <;> simp

def outwardGreedy : ℕ → PrimState V E
  | 0 => ⟨{r},∅⟩
  | n+1 =>
    let t := outwardGreedy n
    match (D.available es t.seen).argmin w with
    | none => t
    | some a => D.grow t a

end Xu.DGraph

namespace Xu.DirectedGrowthExample
open DGraph

def graph : DGraph (Fin 3) (Fin 3) := ⟨inferInstance,![(0,1),(0,2),(2,1)]⟩
def cost : Fin 3 → ℕ := ![2,3,1]
def greedy := (graph.outwardGreedy (List.finRange 3) 0 cost 2).chosen

theorem oriented : graph.Simple ∧ ∀ a b, ¬graph.Opposite a b := by
  unfold Simple Loop Opposite Function.Injective
  decide +kernel

theorem not_minimum : graph.SpanningOutTree 0 greedy ∧ greedy = {0,1} ∧
    greedy.sum cost = 5 ∧ graph.MinimumOutTree 0 cost {1,2} ∧
    ({1,2} : Finset (Fin 3)).sum cost = 4 ∧ ¬graph.MinimumOutTree 0 cost greedy := by
  have h := graph.minimum_branch_correct (List.finRange 3) 0 cost
    (F := {1,2}) List.mem_finRange (by decide +kernel)
  refine ⟨(graph.rooted_choices_iff (List.finRange 3) 0 List.mem_finRange).mp
    (by decide +kernel),by decide +kernel,by decide +kernel,h,by decide +kernel,fun k => ?_⟩
  exact (by decide +kernel : ¬greedy.sum cost ≤ ({1,2} : Finset (Fin 3)).sum cost) (k.2 _ h.1)

end Xu.DirectedGrowthExample
