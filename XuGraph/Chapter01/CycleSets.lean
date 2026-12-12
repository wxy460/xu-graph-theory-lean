import XuGraph.Chapter01.BinaryFamily
import XuGraph.Chapter01.ExtendTrail

namespace Xu
open Finset
open scoped symmDiff
variable {V E : Type*} {x y : V} {e : E} {S T : Finset E}

namespace Chain

def CycleEdges (R : E → V → V → Prop) (S : Finset E) :=
  ∃ x, ∃ p : Chain R x x, p.IsCycle ∧ ∀ e, e ∈ S ↔ e ∈ p.edges

noncomputable def cycleSets [Fintype E] (R : E → V → V → Prop) : Finset (Finset E) := by
  classical
  exact univ.powerset.filter (CycleEdges R)

noncomputable def cyclesThrough [Fintype E] [DecidableEq E] (R : E → V → V → Prop) (e : E) :=
  (cycleSets R).filter (e ∈ ·)

theorem cycle_sets_mem [Fintype E] {R : E → V → V → Prop} :
    S ∈ cycleSets R ↔ CycleEdges R S := by simp [cycleSets]

theorem through_mem [Fintype E] [DecidableEq E] {R : E → V → V → Prop} :
    S ∈ cyclesThrough R e ↔ CycleEdges R S ∧ e ∈ S := by
  rw [cyclesThrough,mem_filter,cycle_sets_mem]

theorem CycleEdges.sum [DecidableEq E] {R : E → V → V → Prop}
    {p : Chain R x x} (tr : p.Trail) (h : ∀ e, e ∈ S ↔ e ∈ p.edges) (f : E → ℕ) :
    ∑ e ∈ S, f e = p.edgeSum f := by
  have eq : S = p.edges.toFinset := by ext e;rw [List.mem_toFinset,h]
  rw [eq,List.sum_toFinset f tr]
  rfl

end Chain

namespace UGraph
variable (G : UGraph V E) [DecidableEq V]

def degreeOn (S : Finset E) (v : V) := ∑ e ∈ S, multiplicity v (G.ends e)

def EvenOn (S : Finset E) := ∀ v, Even (G.degreeOn S v)

theorem walk_incidence_count (p : G.Walk x y) (v : V) :
    p.edgeSum (fun e => multiplicity v (G.ends e)) + (if y = v then 1 else 0) =
      2 * p.vertices.tail.count v + (if x = v then 1 else 0) := by
  induction p with
  | nil => simp [Chain.edgeSum,Chain.edges,Chain.vertices]
  | @cons a b c i h q ih =>
    have tail : q.vertices = b :: q.vertices.tail := by cases q <;> rfl
    change multiplicity v (G.ends i) + q.edgeSum (fun e => multiplicity v (G.ends e)) +
      (if c = v then 1 else 0) = 2 * q.vertices.count v + (if a = v then 1 else 0)
    rw [h,tail,List.count_cons]
    by_cases eq : b = v <;> simp [multiplicity,eq] at ih ⊢ <;> omega

variable [DecidableEq E]

theorem cycle_degree (c : Chain.CycleEdges G.step S) :
    G.EvenOn S ∧ ∀ v, G.degreeOn S v ≤ 2 := by
  obtain ⟨x,p,hp,m⟩ := c
  have eq (v : V) : G.degreeOn S v = 2 * p.vertices.tail.count v := by
    rw [degreeOn,Chain.CycleEdges.sum hp.2.2 m]
    exact Nat.add_right_cancel (G.walk_incidence_count p v)
  refine ⟨fun v => by rw [eq];exact even_two_mul _,?_⟩
  intro v
  have le := List.nodup_iff_count_le_one.mp hp.2.1 v
  rw [eq]
  omega

theorem evenOn_closed : BinaryFamily.Closed G.EvenOn := by
  intro A B a b v
  have sub : A ∩ B ⊆ A ∪ B := Subset.trans inter_subset_left subset_union_left
  let f := fun e => multiplicity v (G.ends e)
  have first := sum_sdiff (f := f) sub
  have second := sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have av : Even (∑ e ∈ A, f e) := a v
  have bv : Even (∑ e ∈ B, f e) := b v
  rw [degreeOn,symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter]
  change Even (∑ e ∈ (A ∪ B) \ (A ∩ B), f e)
  rw [Nat.even_iff] at av bv ⊢
  omega

theorem membership_local (sub : T ⊆ S) (ev : G.EvenOn T) (bound : ∀ v, G.degreeOn S v ≤ 2)
    (m : e ∈ S) (inc : x ∈ G.ends e) :
    e ∈ T ↔ 0 < G.degreeOn T x := by
  let f := fun a => multiplicity x (G.ends a)
  have pos : 0 < f e := by
    unfold f
    generalize G.ends e = p at inc ⊢
    induction p using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp inc with rfl|rfl <;> simp [multiplicity]
  constructor
  · intro mt
    exact pos.trans_le (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) mt)
  intro h
  by_contra out
  have mem := mem_sdiff.mpr ⟨m,out⟩
  have extra := pos.trans_le (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) mem)
  have eq : (∑ i ∈ S \ T, f i) + G.degreeOn T x = G.degreeOn S x := sum_sdiff sub
  have b := bound x
  obtain ⟨r,k⟩ := ev x
  omega

theorem membership_along (sub : T ⊆ S) (ev : G.EvenOn T) (bound : ∀ v, G.degreeOn S v ≤ 2)
    (p : G.Walk x y) (all : ∀ a ∈ p.edges, a ∈ S) :
    ∀ a ∈ p.edges, a ∈ T ↔ 0 < G.degreeOn T x := by
  induction p with
  | nil => simp [Chain.edges]
  | @cons a b c i step q ih =>
    have m := all i List.mem_cons_self
    have left := G.membership_local sub ev bound m (x := a) (by rw [step];simp)
    have right := G.membership_local sub ev bound m (x := b) (by rw [step];simp)
    intro j mj
    rcases List.mem_cons.mp mj with rfl|mj
    · exact left
    exact (ih (fun l ml => all _ (List.mem_cons_of_mem _ ml)) _ mj).trans (right.symm.trans left)

theorem cycle_minimal (c : Chain.CycleEdges G.step S) (m : e ∈ S) :
    BinaryFamily.MinimalAt G.EvenOn e S := by
  obtain ⟨ev,bound⟩ := G.cycle_degree c
  obtain ⟨v,p,_,eq⟩ := c
  refine ⟨ev,m,?_⟩
  intro T sub h n
  have all := G.membership_along sub h bound p (fun a => (eq a).mpr)
  have pos := (all e ((eq e).mp m)).mp n
  exact Subset.antisymm sub fun a ma => (all a ((eq a).mp ma)).mpr pos

end UGraph
end Xu
