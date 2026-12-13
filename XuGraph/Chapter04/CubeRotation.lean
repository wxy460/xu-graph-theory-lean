import XuGraph.Chapter04.RealizationBounds
import XuGraph.Chapter01.CubeDistance
import XuGraph.Chapter01.EulerExamples

namespace Xu
open Finset

theorem Chain.of_sequence {V E : Type*} {R : E → V → V → Prop} {m : ℕ}
    (f : ℕ → V) (a : ∀ i, i < m → ∃ e, R e (f i) (f (i+1))) :
    ∃ p : Chain R (f 0) (f m), p.vertices = (List.range (m+1)).map f := by
  induction m generalizing f with
  | zero => exact ⟨.nil _,rfl⟩
  | succ m ih =>
    obtain ⟨e,b⟩ := a 0 (by omega)
    obtain ⟨p,h⟩ := ih (fun i => f (i+1)) (fun i hi => a _ (by omega))
    refine ⟨.cons e b p,?_⟩
    rw [vertices,h,List.range_succ_eq_map (n := m+1),List.map_cons,List.map_map]
    rfl

namespace CubeRoutes
variable {n d : ℕ}

def rank (a b : Fin d) := if a.val ≤ b.val then b.val - a.val else d - a.val + b.val

def prev (a : Fin d) : Fin d := ⟨if a.val = 0 then d-1 else a.val-1,by split <;> omega⟩

theorem rank_lt (a b : Fin d) : rank a b < d := by unfold rank;split <;> omega

theorem rank_inj (a : Fin d) : Function.Injective (rank a) := by
  intro b c h
  unfold rank at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem rank_onto (a : Fin d) (t : ℕ) (h : t < d) : ∃ b, rank a b = t := by
  let f : Fin d → Fin d := fun b => ⟨rank a b,rank_lt a b⟩
  have i : Function.Injective f := fun _ _ e => rank_inj a (congrArg Fin.val (show f _ = f _ from e))
  obtain ⟨b,v⟩ := Finite.surjective_of_injective i (⟨t,h⟩ : Fin d)
  exact ⟨b,congrArg Fin.val v⟩

theorem rank_prev (a : Fin d) : rank a (prev a) = d-1 := by
  simp only [rank,prev]
  split_ifs <;> omega

theorem other_prev {a b : Fin d} (h : a ≠ b) : rank b (prev a) < rank b a := by
  simp only [rank,prev]
  split_ifs <;> omega

abbrev Word (n : ℕ) := Fin n → Bool
abbrev graph (n : ℕ) := UGraph.asGraph (cube n)
def changed (x y : Word n) : Finset (Fin n) := univ.filter fun i => x i ≠ y i

theorem mem_changed {x y : Word n} {i} : i ∈ changed x y ↔ x i ≠ y i := by simp [changed]

theorem neighbor {x y : Word n} (j : Fin n) (h : ∀ i, x i ≠ y i ↔ i = j) :
    (graph n).Adj x y := by
  rw [graph,UGraph.asGraph_adj]
  change (changed x y).card = 1
  apply card_eq_one.mpr
  exact ⟨j,by ext i;rw [mem_changed,h,mem_singleton]⟩

variable {x y : Word n} (e : Fin d ≃ ↥(changed x y))

def state (a : Fin d) (t : ℕ) : Word n := fun i =>
  if h : i ∈ changed x y then if rank a (e.symm ⟨i,h⟩) < t then y i else x i else x i

theorem at_rank (a b : Fin d) (t : ℕ) :
    state e a t (e b) = if rank a b < t then y (e b) else x (e b) := by
  simp [state,(e b).property]

theorem fixed (a : Fin d) (t : ℕ) {i} (h : i ∉ changed x y) : state e a t i = x i := by
  simp [state,h]

theorem first (a : Fin d) : state e a 0 = x := by funext i;simp [state]

theorem last (a : Fin d) : state e a d = y := by
  funext i
  by_cases h : i ∈ changed x y
  · simp [state,h,rank_lt]
  · exact (fixed e a d h).trans (not_ne_iff.mp (mt mem_changed.mpr h))

theorem step (a : Fin d) (t : ℕ) (h : t < d) :
    (graph n).Adj (state e a t) (state e a (t+1)) := by
  obtain ⟨b,rfl⟩ := rank_onto a t h
  apply neighbor (e b)
  intro i
  by_cases p : i ∈ changed x y
  · obtain ⟨c,hc⟩ := e.surjective ⟨i,p⟩
    obtain rfl : (e c).val = i := congrArg Subtype.val hc
    rw [at_rank,at_rank,Subtype.val_inj,e.injective.eq_iff]
    by_cases h : c = b
    · subst c
      simpa using (mem_changed.mp (e b).property)
    have g := (rank_inj a).ne h
    simp [show rank a c < rank a b + 1 ↔ rank a c < rank a b by omega,h]
  have v : i ≠ (e b).val := fun t => p (t.symm ▸ (e b).property)
  simp [fixed e _ _ p,v]

theorem strict (a : Fin d) {t u : ℕ} (h : t < u) (l : u ≤ d) :
    state e a t ≠ state e a u := by
  obtain ⟨b,hb⟩ := rank_onto a t (by omega)
  intro w
  have v := congrFun w (e b)
  rw [at_rank,at_rank,hb,if_neg (lt_irrefl _),if_pos h] at v
  exact mem_changed.mp (e b).property v

theorem separate {a b : Fin d} (h : a ≠ b) {t u : ℕ} (i : 0 < t) (j : t < d) :
    state e a t ≠ state e b u := by
  intro eq
  have l := congrFun eq (e a)
  have r := congrFun eq (e (prev a))
  rw [at_rank,at_rank,if_pos (show rank a a < t by simp [rank,i])] at l
  rw [at_rank,at_rank,rank_prev,if_neg (by omega)] at r
  by_cases q : rank b a < u
  · rw [if_pos ((other_prev h).trans q)] at r
    exact mem_changed.mp (e (prev a)).property r
  rw [if_neg q] at l
  exact mem_changed.mp (e a).property l.symm

end CubeRoutes
end Xu
