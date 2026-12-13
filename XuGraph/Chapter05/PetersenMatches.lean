import XuGraph.Chapter01.GirthFive
import XuGraph.Chapter05.Factors

namespace Xu.PetersenMatches
open Finset UGraph

abbrev Edge := Fin 3 × Fin 5
def outer (M : Finset Edge) := univ.filter fun i => (0,i) ∈ M
def inner (M : Finset Edge) := univ.filter fun i => (1,i) ∈ M

def fit (A B : Finset (Fin 5)) :=
  ∀ i : Fin 5, ¬(i ∈ A ∧ i-1 ∈ A) ∧ ¬(i ∈ B ∧ i-2 ∈ B) ∧
    ((i ∈ A ∨ i-1 ∈ A) ↔ (i ∈ B ∨ i-2 ∈ B))

instance (A B : Finset (Fin 5)) : Decidable (fit A B) := by unfold fit; infer_instance

def recover (A B : Finset (Fin 5)) :=
  univ.filter fun e : Edge => if e.1 = 0 then e.2 ∈ A else if e.1 = 1 then e.2 ∈ B
    else e.2 ∉ A ∧ e.2-1 ∉ A

def choice (j : Fin 6) : Finset Edge :=
  let i : Fin 5 := ⟨(j.val + 4)%5,by omega⟩
  if j = 0 then univ.image fun x => (2,x)
  else {(2,i),(0,i+1),(0,i+3),(1,i+1),(1,i+2)}

set_option maxHeartbeats 2000000 in
theorem solve : ∀ A B, fit A B → ∃ j, recover A B = choice j := by
  decide +kernel

theorem share : ∀ i j, ((choice i) ∩ (choice j)).Nonempty ∧
    (i ≠ j → ((choice i) ∩ (choice j)).card = 1) := by decide +kernel

theorem all_good (j : Fin 6) : petersen.PerfectMatching (choice j) := by
  rw [perfect_at petersen_girth.1.1]
  revert j
  simp only [ExistsUnique,Finset.mem_coe,Inc]
  decide +kernel

theorem outside : ∀ i e, petersen.Inc e (false,i) ↔ e = (0,i) ∨ e = (0,i-1) ∨ e = (2,i) := by
  unfold Inc
  decide +kernel

theorem inside : ∀ i e, petersen.Inc e (true,i) ↔ e = (1,i) ∨ e = (1,i-2) ∨ e = (2,i) := by
  unfold Inc
  decide +kernel

theorem three {M : Finset Edge} {a b c : Edge} (h : a ≠ b) (g : a ≠ c) (u : b ≠ c)
    (p : ∃! e, e ∈ M ∧ (e = a ∨ e = b ∨ e = c)) :
    ¬(a ∈ M ∧ b ∈ M) ∧ ((a ∈ M ∨ b ∈ M) ↔ c ∉ M) := by
  refine ⟨fun t => h (p.unique ⟨t.1,.inl rfl⟩ ⟨t.2,.inr (.inl rfl)⟩),?_,?_⟩
  · rintro (x|x) z
    · exact g (p.unique ⟨x,.inl rfl⟩ ⟨z,.inr (.inr rfl)⟩)
    exact u (p.unique ⟨x,.inr (.inl rfl)⟩ ⟨z,.inr (.inr rfl)⟩)
  intro n
  obtain ⟨e,⟨m,rfl|rfl|rfl⟩,_⟩ := p
  · exact .inl m
  · exact .inr m
  contradiction

theorem classify {M : Finset Edge} (h : petersen.PerfectMatching M) : ∃ i, M = choice i := by
  have f := (perfect_at petersen_girth.1.1).mp h
  have a (i : Fin 5) := f (false,i)
  have b (i : Fin 5) := f (true,i)
  simp only [Finset.mem_coe,outside] at a
  simp only [Finset.mem_coe,inside] at b
  have r (i : Fin 5) := three (by fin_cases i <;> decide) (by simp) (by simp) (a i)
  have s (i : Fin 5) := three (by fin_cases i <;> decide) (by simp) (by simp) (b i)
  have t : fit (outer M) (inner M) := by
    intro i
    simp only [outer,inner,mem_filter,mem_univ,true_and]
    exact ⟨(r i).1,(s i).1,(r i).2.trans (s i).2.symm⟩
  obtain ⟨j,m⟩ := solve _ _ t
  refine ⟨j,?_⟩
  rw [← m]
  ext ⟨e,i⟩
  have v := (r i).2
  fin_cases e <;> simp [recover,outer,inner]
  tauto

theorem count : {M : Set Edge | petersen.PerfectMatching M}.ncard = 6 := by
  classical
  let g := fun j => (choice j : Set Edge)
  have h : {M : Set Edge | petersen.PerfectMatching M} = Set.range g := by
    apply Set.Subset.antisymm
    · intro M m
      obtain ⟨j,t⟩ := classify (M := M.toFinset) (by simpa using m)
      exact ⟨j,by rw [show g j = (choice j : Set Edge) from rfl,← t,Set.coe_toFinset]⟩
    rintro _ ⟨j,rfl⟩
    exact all_good j
  have d : Function.Injective g := by
    intro i j t
    have u : Function.Injective choice := by unfold Function.Injective;decide +kernel
    exact u (Finset.coe_injective t)
  rw [h,Set.ncard_range_of_injective d,Nat.card_eq_fintype_card,Fintype.card_fin]


theorem not_factorable : ¬ petersen.Factorable 1 := by
  intro h
  obtain ⟨k,p,f,a⟩ := h
  have n : k = 3 := by
    have z := regular_of_partition a (false,0)
    rw [mul_one] at z
    exact z.symm.trans (petersen_girth.2.1 _)
  subst k
  obtain ⟨i,u⟩ := classify ((one_factor petersen_girth.1.1).mp (a 0))
  obtain ⟨j,v⟩ := classify ((one_factor petersen_girth.1.1).mp (a 1))
  obtain ⟨e,t⟩ := (share i j).1
  rw [← u,← v] at t
  simp at t
  exact zero_ne_one (t.1.symm.trans t.2)

end Xu.PetersenMatches
