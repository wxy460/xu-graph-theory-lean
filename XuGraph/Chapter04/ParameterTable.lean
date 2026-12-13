import XuGraph.Chapter04.Figure412
import XuGraph.Chapter04.MatchedDegrees

namespace Xu.Parameters
open Finset

def allows (n d k l : ℕ) := decide (d < n ∧ k ≤ l ∧ l ≤ d ∧ (k = 0 → l = 0) ∧
  (n / 2 ≤ d → l = d) ∧ min d (2*d+2-n) ≤ k)

theorem allows_iff (n d k l : ℕ) : allows n d k l ↔ Realized n d k l := by
  rw [classification,allows,decide_eq_true_eq]
  rfl

def records (limit : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := do
  let n ← List.range (limit+1)
  let d ← List.range n
  let k ← List.range (d+1)
  let l ← List.range (d+1)
  if allows n d k l then pure (n,d,k,l) else []

theorem records_iff (limit n d k l : ℕ) :
    (n,d,k,l) ∈ records limit ↔ n ≤ limit ∧ Realized n d k l := by
  change (n,d,k,l) ∈ (List.range (limit+1)).flatMap (fun i =>
    (List.range i).flatMap (fun j => (List.range (j+1)).flatMap (fun x =>
    (List.range (j+1)).flatMap (fun y => if allows i j x y then [(i,j,x,y)] else [])))) ↔ _
  have mem (i j x y : ℕ) : (n,d,k,l) ∈ (if allows i j x y then [(i,j,x,y)] else []) ↔
      Realized i j x y ∧ (n,d,k,l) = (i,j,x,y) := by
    rw [← allows_iff]
    split <;> simp_all
  simp only [List.mem_flatMap,List.mem_range,mem,Prod.mk.injEq]
  constructor
  · rintro ⟨i,u,j,_,x,_,y,_,r,rfl,rfl,rfl,rfl⟩
    exact ⟨by omega,r⟩
  rintro ⟨u,r⟩
  obtain ⟨s,t,w,_⟩ := necessary r
  exact ⟨_,by omega,_,s,_,by omega,_,by omega,r,rfl,rfl,rfl,rfl⟩

def between (n d k l x y : ℕ) : Prop :=
  if d+d+2 ≤ n then y < l ∧ x = if y < k then y else 0 else x < k

instance (n d k l x y : ℕ) : Decidable (between n d k l x y) := by
  unfold between
  infer_instance

def bridges (n d k l : ℕ) : List (ℕ × ℕ) :=
  (((List.range (d+1)) ×ˢ (List.range (n-d-1))).filter
    fun p => decide (between n d k l p.1 p.2)).map fun p => (p.1,p.2+d+1)

theorem bridges_iff (d b k l : ℕ) (x : Fin (d+1)) (y : Fin (b+1)) :
    (x.val,y.val+d+1) ∈ bridges (d+b+2) d k l ↔
      (if d ≤ b then sparse d b k l else joined d b k).graph.Adj (.inl x) (.inr y) := by
  rw [Links.adjacent]
  simp only [bridges,List.mem_map,List.mem_filter,List.mem_product,List.mem_range,
    decide_eq_true_eq,Prod.mk.injEq,Nat.add_left_inj,Prod.exists]
  constructor
  · rintro ⟨u,v,⟨_,a⟩,rfl,rfl⟩
    unfold between at a
    split
    · rw [if_pos (by omega)] at a
      exact a
    rw [if_neg (by omega)] at a
    exact a
  intro h
  refine ⟨x.val,y.val,⟨⟨x.isLt,by omega⟩,?_⟩,rfl,rfl⟩
  unfold between
  split
  · rw [if_pos (by omega)] at h
    exact h
  rw [if_neg (by omega)] at h
  exact h

end Xu.Parameters
