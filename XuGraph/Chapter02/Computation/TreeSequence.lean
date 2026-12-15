import XuGraph.Chapter02.Computation.Certificates
import XuGraph.Chapter02.Steiner

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {V E : Type} {G : UGraph V E} {S U : Set V} {x y : V} {t : ℕ → V}
open Finset

def covered (t : ℕ → V) (k : ℕ) : Set V := {y | ∃ i ≤ k, t i = y}

def Parents (R : V → V → Prop) (t : ℕ → V) (k : ℕ) :=
  ∀ i ≤ k, 0 < i → ∃ j < i, t j = t i ∨ R (t j) (t i)

theorem covered_first (t : ℕ → V) (k : ℕ) : t 0 ∈ covered t k := ⟨0,Nat.zero_le _,rfl⟩

theorem append_position (t : ℕ → V) (k : ℕ) (y : V) :
    covered (update t (k+1) y) (k+1) = insert y (covered t k) := by
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases hi.eq_or_lt with rfl|h
    · simp
    exact .inr ⟨i,Nat.le_of_lt_succ h,(update_of_ne h.ne y t).symm⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨_,le_rfl,update_self ..⟩
  exact ⟨i,by omega,update_of_ne (by omega) _ _⟩

theorem Parents.more {R : V → V → Prop} (p : Parents R t k)
    (a : x ∈ covered t k) (b : x = y ∨ R x y) :
    Parents R (update t (k+1) y) (k+1) := by
  intro i hi pos
  rcases hi.eq_or_lt with rfl|lt
  · obtain ⟨j,hj,rfl⟩ := a
    exact ⟨j,by omega,by rw [update_self,update_of_ne (by omega)];exact b⟩
  obtain ⟨j,hj,c⟩ := p i (by omega) pos
  exact ⟨j,hj,by rw [update_of_ne (show j ≠ k+1 by omega),update_of_ne lt.ne];exact c⟩

theorem step_out (h : G.Joined U) (hx : x ∈ U) (hy : y ∈ U)
    (a : x ∈ S) (b : y ∉ S) : ∃ i ∈ U, ∃ j ∈ U, i ∈ S ∧ j ∉ S ∧ G.Adj i j := by
  by_contra bad
  apply b
  apply h (· ∈ S) _ _ hx _ hy a
  intro i hi j hj e
  exact ⟨fun u => Classical.byContradiction fun v => bad ⟨i,hi,j,hj,u,v,e⟩,
    fun v => Classical.byContradiction fun u => bad ⟨j,hj,i,hi,v,u,G.adj_symm e⟩⟩

theorem enumerate [Finite V] (h : G.Joined U) (hx : x ∈ U) (k : ℕ) :
    ∃ t, t 0 = x ∧ Parents G.Adj t k ∧ covered t k ⊆ U ∧
      (U ⊆ covered t k ∨ (covered t k).ncard = k+1) := by
  induction k with
  | zero =>
    have eq : covered (fun _ => x) 0 = {x} := by ext;simp [covered,eq_comm]
    refine ⟨fun _ => x,rfl,fun i hi hp => by omega,?_,.inr ?_⟩
    · rwa [eq,Set.singleton_subset_iff]
    rw [eq,Set.ncard_singleton]
  | succ k ih =>
    obtain ⟨t,a,p,b,c⟩ := ih
    have q : x ∈ covered t k := a ▸ covered_first t k
    by_cases full : U ⊆ covered t k
    · refine ⟨update t (k+1) x,by simp [a],p.more q (.inl rfl),?_,.inl ?_⟩
      · rw [append_position];exact Set.insert_subset hx b
      rw [append_position];exact full.trans (Set.subset_insert _ _)
    obtain ⟨y,hy,v⟩ := Set.not_subset.mp full
    obtain ⟨i,_,j,hj,hi,nj,e⟩ := step_out h hx hy q v
    refine ⟨update t (k+1) j,by simp [a],p.more hi (.inr e),?_,.inr ?_⟩
    · rw [append_position];exact Set.insert_subset hj b
    rw [append_position,Set.ncard_insert_of_notMem nj,c.resolve_left full]

theorem enumerate_all [Finite V] (h : G.Joined U) (hx : x ∈ U) (m : U.ncard ≤ k+1) :
    ∃ t, t 0 = x ∧ Parents G.Adj t k ∧ U ⊆ covered t k := by
  obtain ⟨t,a,p,b,c⟩ := enumerate h hx k
  refine ⟨t,a,p,?_⟩
  by_contra bad
  exact (Set.ncard_lt_ncard (show covered t k ⊂ U from ⟨b,bad⟩)).not_ge
    (m.trans_eq (c.resolve_left bad).symm)


end

end Xu.Complexity.Stack
