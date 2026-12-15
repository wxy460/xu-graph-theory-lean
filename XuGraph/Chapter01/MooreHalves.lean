import XuGraph.Chapter01.MooreFringe

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V] {f : V → Bool}

def inside (G : UGraph V E) (f : V → Bool) (x : V) :=
  (near G x).filter fun y => f y = f x

def side (f : V → Bool) (u : Bool) := univ.filter fun x => f x = u

@[simp] theorem in_side {u : Bool} : x ∈ side f u ↔ f x = u := by simp [side]

@[simp] theorem in_inside : y ∈ inside G f x ↔ G.Adj x y ∧ f y = f x := by
  simp [inside]

structure Halves (G : UGraph V E) (f : V → Bool) : Prop extends Local G where
  two : ∀ x, #(inside G f x) = 2

theorem Pentagon.beside (p : Pentagon G) (r : Local G) (i : F) :
    #(inside G p.tint (p.atV i)) = 2 := by
  have eq : inside G p.tint (p.atV i) = (univ.filter (Rim i)).image p.atV := by
    ext y
    rw [in_inside,p.base,mem_image]
    constructor
    · rintro ⟨a,t⟩
      have h : p.Has y := by
        by_contra n
        have te := (p.tint_iff _).mpr ⟨n,i,G.adj_symm a⟩
        rw [t] at te
        contradiction
      obtain ⟨j,rfl⟩ := h
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(p.induced r _ _).mp a⟩,rfl⟩
    rintro ⟨j,m,rfl⟩
    exact ⟨p.join (mem_filter.mp m).2,p.base j⟩
  rw [eq,card_image_of_injective _ (p.inj r)]
  exact (by decide : ∀ j : F, #(univ.filter (Rim j)) = 2) i

theorem Pentagon.split (p : Pentagon G) (r : Rules G d) (hd : d = 3 ∨ d = 7) :
    Halves G p.tint := by
  refine ⟨r.toLocal,fun x => ?_⟩
  by_cases h : p.Has x
  · obtain ⟨i,rfl⟩ := h
    exact p.beside r.toLocal i
  have count := p.fringe_count r.toLocal h
  cases t : p.tint x with
  | true =>
    rw [p.two_holes r.toLocal t] at count
    simpa only [inside,t] using count
  | false =>
    rw [p.five_holes h t] at count
    have b := card_filter_add_card_filter_not (s := near G x) fun y => p.tint y = true
    rw [count,r.degree] at b
    simp only [inside,t,Bool.not_eq_true] at b ⊢
    omega

theorem other_side (r : Rules G d) (s : Halves G f) (x : V) :
    #((near G x).filter fun y => f y ≠ f x) = d-2 := by
  have h := card_filter_add_card_filter_not (s := near G x) fun y => f y = f x
  change #(inside G f x) + #((near G x).filter fun y => f y ≠ f x) = _ at h
  rw [s.two,r.degree] at h
  omega

theorem count_side (r : Rules G d) (s : Halves G f) (hd : d = 3 ∨ d = 7) (u : Bool) :
    #(side f u) = (d-2)*5 := by
  have eq (b : Bool) (x : V) (m : x ∈ side f b) :
      ∑ y ∈ side f (!b), (if G.Adj x y then 1 else 0 : ℕ) = d-2 := by
    rw [← card_filter,← other_side r s x]
    congr 1
    ext y
    simp only [mem_filter,in_side,mem_near,in_side.mp m]
    cases b <;> cases f y <;> simp
  have balance : #(side f u) * (d-2) = #(side f (!u)) * (d-2) := by
    have total (b : Bool) :
        ∑ x ∈ side f b, ∑ y ∈ side f (!b), (if G.Adj x y then 1 else 0 : ℕ) =
        #(side f b) * (d-2) := by
      rw [sum_congr rfl (eq b),sum_const,smul_eq_mul]
    rw [← total,← total (!u),Bool.not_not,sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [show G.Adj y x ↔ G.Adj x y from ⟨G.adj_symm,G.adj_symm⟩]
  have card := card_filter_add_card_filter_not (s := univ) fun x => f x = u
  have c : (univ.filter fun x => ¬f x = u) = side f (!u) := by
    ext x
    cases u <;> simp
  rw [c,card_univ,r.size] at card
  change #(side f u) + #(side f (!u)) = _ at card
  rcases hd with rfl|rfl <;> norm_num at balance card ⊢ <;> omega

end MooreUnique

end
end Xu
