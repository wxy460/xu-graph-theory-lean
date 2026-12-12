import XuGraph.Chapter02.RootedDistances
import XuGraph.Chapter01.Topological

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {x y : V}

theorem forget_direction (p : D.DirectedWalk x y) :
    ∃ q : D.underlying.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e a p ih =>
    obtain ⟨q,v,w⟩ := ih
    exact ⟨.cons e (D.compatible a) q,congrArg (List.cons _) v,congrArg (List.cons _) w⟩

theorem forest_acyclic (f : D.Forest) : Chain.Acyclic D.step := by
  rintro ⟨_,v,p,c,rfl⟩
  obtain ⟨q,a,b⟩ := D.forget_direction p
  apply f
  refine ⟨_,v,q,⟨?_,?_,?_⟩,rfl⟩
  · rw [Chain.length,b]
    exact c.1
  · rw [a]
    exact c.2.1
  rw [Chain.Trail,b]
  exact c.2.2

variable [Fintype E] [DecidableEq V]

theorem in_positive_iff (y : V) : 0 < D.inDegree y ↔ ∃ e, D.head e = y := by
  simp [inDegree,Finset.Nonempty]

variable [Fintype V]

theorem one_parent_reach (h : Chain.Acyclic D.step) (pos : ∀ v, v ≠ x → 0 < D.inDegree v) :
    ∀ v, D.Reaches x v := by
  obtain ⟨f,rise⟩ := D.topological_order h
  suffices ∀ k : ℕ, ∀ v, (f v).val = k → D.Reaches x v from fun v => this _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v eq
    by_cases e : v = x
    · subst v;exact .refl
    obtain ⟨a,p⟩ := (D.in_positive_iff v).mp (pos _ e)
    have arc : D.Arc (D.tail a) v := ⟨a,Prod.ext rfl p⟩
    have lt : (f (D.tail a)).val < k := eq ▸ (show (f (D.tail a)).val < (f v).val from rise _ _ arc)
    exact Relation.ReflTransGen.tail (ih _ lt _ rfl) arc

theorem out_tree_degrees (x : V) :
    D.OutTree x ↔ Chain.Acyclic D.step ∧ D.inDegree x = 0 ∧
      ∀ y, y ≠ x → D.inDegree y = 1 := by
  let g := fun y => if y = x then 0 else 1
  have sum : (∑ y, g y) + 1 = D.order := by
    have eq : (∑ y, g y) + (∑ y, if y = x then 1 else 0) = ∑ _ : V, 1 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      unfold g
      split <;> simp
    simpa [order] using eq
  constructor
  · rintro ⟨t,r⟩
    have count : D.size + 1 = D.order := (D.underlying.tree_size.mp t).2
    have le : ∀ y ∈ (univ : Finset V), g y ≤ D.inDegree y := by
      intro y _
      unfold g
      split
      · exact Nat.zero_le _
      next ne =>
        apply (D.in_positive_iff y).mpr
        obtain ⟨e,_,m⟩ := (D.reach_iff_cut _ _).mp (r y) {y}ᶜ
          (show x ≠ y from Ne.symm ne) (fun n => n rfl)
        exact ⟨e,not_not.mp m⟩
    have eq := (sum_eq_sum_iff_of_le le).mp
      (show ∑ y, g y = ∑ y, D.inDegree y by rw [D.degree_sums.2];omega)
    exact ⟨D.forest_acyclic t.2,by simpa [g] using (eq x (mem_univ _)).symm,
      fun y n => by simpa [g,n] using (eq y (mem_univ _)).symm⟩
  rintro ⟨acyc,z,one⟩
  have r := D.one_parent_reach acyc (x := x) fun y n => (one y n).symm ▸ Nat.zero_lt_one
  have eq : g = D.inDegree := by
    funext y
    by_cases e : y = x
    · simp [g,e,z]
    simp [g,e,one y e]
  rw [eq,D.degree_sums.2] at sum
  have adj (y) : D.related.r x y := Relation.ReflTransGen.mono (r := D.Arc) (p := D.Adj)
    (fun _ _ a => Or.inl a) (r y)
  have conn : D.Connected := fun u v => D.related.trans (D.related.symm (adj u)) (adj v)
  exact ⟨D.underlying.tree_size.mpr ⟨D.connected_underlying.mp conn,sum⟩,r⟩

end Xu.DGraph
