import XuGraph.Chapter01.DegreeDiameterList

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

structure Local (G : UGraph V E) : Prop where
  simple : G.Simple
  triangle : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → False
  square : ∀ ⦃x y a b⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b
  via : ∀ ⦃x y⦄, x ≠ y → ¬ G.Adj x y → ∃ a, G.Adj x a ∧ G.Adj y a

theorem Local.ne (r : Local G) (xy : G.Adj x y) : x ≠ y := by
  rintro rfl
  exact (G.toSimpleGraph r.simple).loopless.irrefl x xy

theorem Local.close (r : Local G) (ab : G.Adj a b) (bc : G.Adj b c) (cx : G.Adj c x)
    (ac : a ≠ c) (bx : b ≠ x) : ∃ z, G.Adj a z ∧ G.Adj x z := by
  apply r.via
  · rintro rfl
    exact r.triangle ab (G.adj_symm cx) bc
  intro ax
  exact bx (r.square ac ab (G.adj_symm bc) ax cx)

variable [Fintype V]

def near (G : UGraph V E) (x : V) : Finset V := univ.filter (G.Adj x)

@[simp] theorem mem_near : y ∈ near G x ↔ G.Adj x y := by simp [near]

structure Rules (G : UGraph V E) (d : ℕ) : Prop extends Local G where
  degree : ∀ x, #(near G x) = d
  size : Fintype.card V = d^2+1

theorem rules [Fintype E] [DecidableEq V] (h : G.Moore d 2) (hd : 1 ≤ d) : Rules G d := by
  have s := G.moore_two_simple h hd
  have one {x y} (n : x ≠ y) : (G.adjMatrix ^ 2) x y + G.adjMatrix x y = 1 := by
    have q := (G.moore_two_entries h hd x).2 y
    rwa [Matrix.add_apply,if_neg n] at q
  refine ⟨⟨s,?_,?_,?_⟩,?_,G.moore_two_order h hd⟩
  · intro x y z xy xz yz
    have n : x ≠ y := by rintro rfl;exact (G.toSimpleGraph s).loopless.irrefl x xy
    have pos := UGraph.square_positive ((G.adj_pos _ _).mpr xz)
      ((G.adj_pos _ _).mpr (G.adj_symm yz))
    have u := (G.adj_pos _ _).mpr xy
    have e := one n
    omega
  · intro x y a b n xa ya xb yb
    by_contra ab
    let f := fun z => G.adjMatrix x z * G.adjMatrix z y
    have pa : 0 < f a := Nat.mul_pos ((G.adj_pos _ _).mpr xa)
      ((G.adj_pos _ _).mpr (G.adj_symm ya))
    have pb : 0 < f b := Nat.mul_pos ((G.adj_pos _ _).mpr xb)
      ((G.adj_pos _ _).mpr (G.adj_symm yb))
    have le : f a + f b ≤ (G.adjMatrix ^ 2) x y := by
      rw [pow_two,Matrix.mul_apply,← sum_pair ab (f := f)]
      exact sum_le_sum_of_subset (subset_univ _)
    have t := one n
    omega
  · intro x y n m
    have le := Chain.diameter_le.mp h.1.2 x y
    rw [Nat.cast_ofNat] at le
    obtain ⟨a,b,c⟩ := ((Chain.distance_two.mp le).resolve_left n).resolve_left m
    exact ⟨a,b,G.adj_symm c⟩
  intro x
  rw [near,card_filter,← (G.moore_two_regular h hd x),← G.adj_row]
  apply sum_congr rfl
  intro y _
  have t := G.adj_pos x y
  rcases G.simple_adj_value s x y with e|e <;> simp [e] at t ⊢ <;> simp [t]

end MooreUnique

end
end Xu
