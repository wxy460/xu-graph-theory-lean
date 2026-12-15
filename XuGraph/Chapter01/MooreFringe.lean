import XuGraph.Chapter01.MoorePentagon

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

namespace Pentagon

variable (p : Pentagon G)

def tint (x : V) : Bool := decide (¬p.Has x ∧ ∃ i, G.Adj x (p.atV i))

theorem tint_iff (x : V) : p.tint x = true ↔ ¬p.Has x ∧ ∃ i, G.Adj x (p.atV i) := by
  simp only [tint,decide_eq_true_eq]

theorem base (i : F) : p.tint (p.atV i) = false := by simp [tint,p.contains i]

def holes (x : V) := univ.filter fun j : F =>
  ¬G.Adj x (p.atV j) ∧ ∀ i, G.Adj x (p.atV i) → ¬Rim i j

theorem missing {i : F} :
    i ∈ p.holes x ↔ ¬G.Adj x (p.atV i) ∧ ∀ j, G.Adj x (p.atV j) → ¬Rim j i := by
  simp [holes]

variable (r : Local G)
include r

theorem from_hole (hx : ¬p.Has x) (i : F) (hi : i ∈ p.holes x) :
    ∃ y, G.Adj x y ∧ p.tint y = true ∧ G.Adj y (p.atV i) := by
  have ne : x ≠ p.atV i := fun e => hx ⟨i,e.symm⟩
  obtain ⟨y,a,b⟩ := r.via ne (p.missing.mp hi).1
  refine ⟨y,a,(p.tint_iff y).mpr ⟨?_,i,G.adj_symm b⟩,G.adj_symm b⟩
  rintro ⟨j,rfl⟩
  exact (p.missing.mp hi).2 j a ((p.induced r _ _).mp (G.adj_symm b))

theorem to_hole (hx : ¬p.Has x) {i : F} (xy : G.Adj x y) (ty : p.tint y = true)
    (a : G.Adj y (p.atV i)) : i ∈ p.holes x := by
  refine p.missing.mpr ⟨fun e => r.triangle xy e a,?_⟩
  intro j xj ji
  have ne : x ≠ p.atV i := fun e => hx ⟨i,e.symm⟩
  have same := r.square ne xj (G.adj_symm (p.join ji)) xy (G.adj_symm a)
  exact ((p.tint_iff y).mp ty).1 ⟨j,same⟩

theorem fringe_count [Fintype V] (hx : ¬p.Has x) :
    #((near G x).filter fun y => p.tint y = true) = #(p.holes x) := by
  choose f hf using p.from_hole r hx
  symm
  apply card_bij f
  · exact fun i h => mem_filter.mpr ⟨mem_near.mpr (hf i h).1,(hf i h).2.1⟩
  · intro i hi j hj e
    have no := ((p.tint_iff _).mp (hf i hi).2.1).1
    exact p.one_neighbor r no (hf i hi).2.2 (e.symm ▸ (hf j hj).2.2)
  intro y m
  obtain ⟨n,t⟩ := mem_filter.mp m
  obtain ⟨i,b⟩ := ((p.tint_iff _).mp t).2
  have a := mem_near.mp n
  have h := p.to_hole r hx a t b
  exact ⟨i,h,r.square (fun e => hx ⟨i,e.symm⟩) (hf i h).1
    (G.adj_symm (hf i h).2.2) a (G.adj_symm b)⟩

theorem two_holes (h : p.tint x = true) : #(p.holes x) = 2 := by
  obtain ⟨n,i,a⟩ := (p.tint_iff _).mp h
  have e : p.holes x = univ.filter (Across i) := by
    ext j
    simp only [missing,mem_filter,mem_univ,true_and,across_iff]
    refine ⟨fun t => ⟨?_,t.2 i a⟩,fun t => ⟨fun b => t.1 (p.one_neighbor r n a b),?_⟩⟩
    · rintro rfl
      exact t.1 a
    intro l b
    rw [← p.one_neighbor r n a b]
    exact t.2
  rw [e]
  exact (by decide : ∀ l : F, #(univ.filter (Across l)) = 2) i

omit r in
theorem five_holes (hx : ¬p.Has x) (h : p.tint x = false) : #(p.holes x) = 5 := by
  have not (i : F) : ¬ G.Adj x (p.atV i) := fun a => by
    have t := (p.tint_iff x).mpr ⟨hx,i,a⟩
    rw [h] at t
    contradiction
  simp [holes,not,F]

end Pentagon

end MooreUnique

end
end Xu
