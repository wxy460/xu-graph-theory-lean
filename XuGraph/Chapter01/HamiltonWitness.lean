import XuGraph.Chapter01.HamiltonSearch

namespace Xu.Hamilton
variable {V E : Type*} [DecidableEq V]

def witness (neighbors : V → List V) (t : V) : ℕ → V → List V → Option (List V)
  | 0,a,_ => if a = t then some [a] else none
  | k+1,a,seen => (neighbors a).findSome? fun b =>
      if b ∈ seen then none else (witness neighbors t k b (b :: seen)).map (a :: ·)

theorem witness_found (neighbors : V → List V) (t : V) (k : ℕ) (a : V) (seen : List V) :
    (witness neighbors t k a seen).isSome = search neighbors t k a seen := by
  induction k generalizing a seen with
  | zero => by_cases h : a = t <;> simp [witness,search,h]
  | succ k ih =>
    apply Bool.eq_iff_iff.mpr
    rw [witness,search,List.findSome?_isSome_iff,List.any_eq_true]
    apply exists_congr
    intro b
    by_cases m : b ∈ seen <;> simp [m,ih]

theorem witness_valid {R : E → V → V → Prop} {neighbors : V → List V}
    (ok : ∀ a b, b ∈ neighbors a ↔ ∃ e, R e a b) {a t : V} {k : ℕ} {seen vs : List V}
    (eq : witness neighbors t k a seen = some vs) :
    ∃ p : Chain R a t, p.vertices = vs ∧ p.length = k ∧
      p.vertices.tail.Nodup ∧ p.vertices.tail.Disjoint seen := by
  induction k generalizing a seen vs with
  | zero =>
    rw [witness] at eq
    split at eq
    · rename_i h
      subst a
      cases eq
      exact ⟨.nil _,rfl,rfl,.nil,by simp [Chain.vertices]⟩
    contradiction
  | succ k ih =>
    rw [witness] at eq
    obtain ⟨b,m,h⟩ := List.exists_of_findSome?_eq_some eq
    obtain ⟨e,he⟩ := (ok _ _).mp m
    split at h
    · contradiction
    rename_i fresh
    obtain ⟨l,r,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q,v,len,nd,dis⟩ := ih r
    refine ⟨.cons e he q,congrArg (List.cons _) v,congrArg Nat.succ len,?_,?_⟩
    · rw [Chain.vertices,List.tail_cons,q.first_tail,List.nodup_cons]
      exact ⟨fun m => dis m List.mem_cons_self,nd⟩
    rw [Chain.vertices,List.tail_cons,q.first_tail]
    intro v m n
    rcases List.mem_cons.mp m with rfl|m
    · exact fresh n
    exact dis m (List.mem_cons_of_mem _ n)

end Xu.Hamilton
