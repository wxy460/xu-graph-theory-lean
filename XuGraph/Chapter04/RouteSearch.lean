import XuGraph.Chapter04.Successive
import XuGraph.Chapter04.LabelTables
import Mathlib.Data.List.MinMax

namespace Xu.DGraph
variable {V E : Type*} [DecidableEq V] (D : DGraph V E)
  (out : V → List E) (A : E → Bool)

def boundedPaths (y : V) : ℕ → V → List V → List (List E)
  | 0,x,_ => if x = y then [[]] else []
  | n+1,x,used =>
    (if x = y then [[]] else []) ++ (out x).flatMap fun e =>
      if D.tail e = x ∧ A e ∧ D.head e ∉ used then
        (boundedPaths y n (D.head e) (D.head e :: used)).map (e :: ·)
      else []

theorem boundedPaths_iff (c : LabelQueue.Covers D out) {x y : V} {used : List V}
    {l : List E} {n : ℕ} :
    l ∈ D.boundedPaths out A y n x used ↔ ∃ p : D.DirectedWalk x y,
      p.edges = l ∧ p.length ≤ n ∧ D.Allowed (fun e => A e) p ∧ p.vertices.tail.Nodup ∧
      ∀ v ∈ p.vertices.tail, v ∉ used := by
  induction n generalizing x used l with
  | zero =>
    rw [boundedPaths]
    constructor
    · split
      · next h => subst x;intro a;rw [List.mem_singleton.mp a]
                  exact ⟨.nil _,rfl,le_rfl,by simp [Allowed,Chain.edges,Chain.vertices]⟩
      simp
    rintro ⟨p,rfl,h,_⟩
    cases p with
    | nil => simp [Chain.edges]
    | cons => exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    rw [boundedPaths,List.mem_append]
    constructor
    · rintro (a|a)
      · split at a
        · next h => subst x;rw [List.mem_singleton.mp a]
                    exact ⟨.nil _,rfl,Nat.zero_le _,by simp [Allowed,Chain.edges,Chain.vertices]⟩
        contradiction
      obtain ⟨e,_,b⟩ := List.mem_flatMap.mp a
      split at b
      · next w =>
          obtain ⟨r,k,rfl⟩ := List.mem_map.mp b
          obtain ⟨q,rfl,t,h,u,v⟩ := ih.mp k
          have s : D.ends e = (x,D.head e) := Prod.ext w.1 rfl
          refine ⟨.cons e s q,rfl,Nat.succ_le_succ t,?_,?_,?_⟩
          · intro i m
            rcases List.mem_cons.mp m with rfl|m
            · exact w.2.1
            exact h i m
          · change q.vertices.Nodup
            rw [D.head_sequence] at v u ⊢
            exact List.nodup_cons.mpr ⟨fun j => v _ j List.mem_cons_self,u⟩
          change ∀ z ∈ q.vertices, z ∉ used
          rw [D.head_sequence] at v ⊢
          intro z j k
          rcases List.mem_cons.mp j with rfl|j
          · exact w.2.2 k
          exact v z j (List.mem_cons_of_mem _ k)
      contradiction
    rintro ⟨p,rfl,t,h,u,v⟩
    cases p with
    | nil => exact .inl (by simp [Chain.edges])
    | @cons x z y e w q =>
      have a : D.tail e = x := congrArg Prod.fst w
      have b : D.head e = z := congrArg Prod.snd w
      change q.vertices.Nodup at u
      change ∀ i ∈ q.vertices, i ∉ used at v
      refine .inr (List.mem_flatMap.mpr ⟨e,a ▸ c e,?_⟩)
      rw [if_pos (show D.tail e = x ∧ A e ∧ D.head e ∉ used from
        ⟨a,h _ List.mem_cons_self,b.symm ▸ v z q.start_mem⟩),b]
      refine List.mem_map.mpr ⟨q.edges,ih.mpr ⟨q,rfl,Nat.le_of_succ_le_succ t,
        fun i m => h i (List.mem_cons_of_mem _ m),u.tail,?_⟩,rfl⟩
      intro i m j
      rcases List.mem_cons.mp j with rfl|j
      · rw [D.head_sequence] at u m
        exact (List.nodup_cons.mp u).1 m
      exact v i (List.mem_of_mem_tail m) j

end Xu.DGraph
