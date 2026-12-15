import XuGraph.Chapter07.CliqueSharp

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

namespace Sharp
variable {π : B →* Equiv.Perm V} (s : Sharp π) {a b : B}

include s in
theorem determined (xy : x ≠ y) (h : π a x = π b x) (i : π a y = π b y) : a = b :=
  (s xy ((π b).injective.ne xy)).unique ⟨h,i⟩ ⟨rfl,rfl⟩

include s in
theorem unique_fixed (xy : x ≠ y) (h : π b x = x) (i : π b y = y) : b = 1 :=
  s.determined xy (h.trans (by simp)) (i.trans (by simp))

def Free (π : B →* Equiv.Perm V) (a : B) : Prop := ∀ z, π a z ≠ z

variable [Fintype V] [Fintype B]

def moves (π : B →* Equiv.Perm V) (x y : V) : Finset B := univ.filter fun a => π a x = y

def hits (π : B →* Equiv.Perm V) (x y : V) : Finset B :=
  (moves π x y).filter fun a => ∃ z, π a z = z

omit [Fintype V] in
theorem mem_moves : a ∈ moves π x y ↔ π a x = y := by simp [moves]

theorem mem_hits : a ∈ hits π x y ↔ π a x = y ∧ ∃ z, π a z = z := by
  simp only [hits,mem_filter,mem_moves]

include s in
theorem move_count (xy : x ≠ y) : #(moves π x y) = Fintype.card V - 1 := by
  rw [← card_univ,← card_erase_of_mem (mem_univ y)]
  apply card_bij (fun a _ => π a y)
  · intro a h
    exact mem_erase.mpr ⟨((π a).injective.ne xy.symm).trans_eq (mem_moves.mp h),mem_univ _⟩
  · intro a ha b hb e
    exact s.determined xy ((mem_moves.mp ha).trans (mem_moves.mp hb).symm) e
  intro z hz
  obtain ⟨a,⟨r,t⟩,_⟩ := s xy (mem_erase.mp hz).1.symm
  exact ⟨a,mem_moves.mpr r,t⟩

include s in
theorem hit_count (xy : x ≠ y) : #(hits π x y) = Fintype.card V - 1 - 1 := by
  rw [← card_univ,← card_erase_of_mem (mem_univ y),
    ← card_erase_of_mem (mem_erase.mpr ⟨xy,mem_univ _⟩)]
  apply card_bij fun a ha => (mem_hits.mp ha).2.choose
  · intro a ha
    have e := (mem_hits.mp ha).2.choose_spec
    have h := (mem_hits.mp ha).1
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · intro r
      rw [r,h] at e
      exact xy e.symm
    intro r
    rw [r] at e
    exact xy ((π a).injective (h.trans e.symm))
  · intro a ha b hb e
    have i := (mem_hits.mp ha).2.choose_spec
    rw [e] at i
    have j := (mem_hits.mp hb).2.choose_spec
    have hy := (mem_hits.mp hb).1
    refine s.determined (x := x) (y := (mem_hits.mp hb).2.choose) ?_
      ((mem_hits.mp ha).1.trans hy.symm) (i.trans j.symm)
    intro eq
    rw [← eq,hy] at j
    exact xy j.symm
  intro z hz
  obtain ⟨zx,hz⟩ := mem_erase.mp hz
  obtain ⟨a,⟨h,i⟩,_⟩ := s zx.symm (mem_erase.mp hz).1.symm
  have ha : a ∈ hits π x y := mem_hits.mpr ⟨h,z,i⟩
  refine ⟨a,ha,?_⟩
  by_contra ne
  have eq := s.unique_fixed ne (mem_hits.mp ha).2.choose_spec i
  exact xy (by simpa [eq] using h)

include s in
theorem unique_free (xy : x ≠ y) : ∃! a, π a x = y ∧ Free π a := by
  have ss : hits π x y ⊆ moves π x y := filter_subset _ _
  have c : #(moves π x y \ hits π x y) = 1 := by
    rw [card_sdiff_of_subset ss,s.move_count xy,s.hit_count xy]
    have := Fintype.one_lt_card_iff.mpr (show ∃ a b : V, a ≠ b from ⟨x,y,xy⟩)
    omega
  obtain ⟨a,h⟩ := card_eq_one.mp c
  have e (b : B) : π b x = y ∧ Free π b ↔ b = a := by
    conv_rhs => rw [← mem_singleton,← h]
    rw [mem_sdiff,mem_moves,mem_hits]
    by_cases e : π b x = y <;> simp [e,Free]
  exact ⟨a,(e a).mpr rfl,fun b hb => (e b).mp hb⟩

end Sharp

end Double

end Replacement

end
end Xu
