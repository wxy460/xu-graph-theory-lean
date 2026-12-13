import XuGraph.Chapter06.DegreeTail

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

variable {J : V → Finset E} {x y : V}

def Tied (J : V → Finset E) (x : V) (S : Finset E) :=
  (∀ y, level (J y) S ≤ level (J x) S) ∧ ∃ y ≠ x, level (J y) S = level (J x) S

def Raised (J : V → Finset E) (x : V) (b t : ℕ) (T : Finset E) :=
  ∃ S, Tied J x S ∧ level (J x) S ≤ b ∧ S ⊆ T ∧ T \ S ⊆ J x ∧
    level (J x) T = level (J x) S + t

noncomputable def atStep (J : V → Finset E) (x : V) (b t : ℕ) :=
  univ.filter (Raised J x b t)

@[simp] theorem atStep_iff : T ∈ atStep J x b t ↔ Raised J x b t T :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype E] in
theorem start (e : Tied J x S) (p : level (J x) S ≤ b) : Raised J x b 0 S :=
  ⟨S,e,p,Subset.rfl,by simp,rfl⟩

omit [Fintype E] in
theorem Raised.next (h : Raised J x b t S) (u : Next (J x) S T) : Raised J x b (t+1) T := by
  obtain ⟨R,d,p,s,z,v⟩ := h
  have g := u.jump
  obtain ⟨e,i,rfl⟩ := u
  refine ⟨R,d,p,s.trans (subset_insert ..),?_,by omega⟩
  intro f m
  obtain ⟨j,o⟩ := mem_sdiff.mp m
  rcases mem_insert.mp j with rfl|w
  · exact (mem_sdiff.mp i).1
  exact z (mem_sdiff.mpr ⟨w,o⟩)

omit [Fintype E] in
theorem Raised.cap (h : Raised J x b t S) : level (J x) S ≤ b+t := by
  obtain ⟨_,_,p,_,_,r⟩ := h
  omega

theorem step_size {x : V} (pos : b+t < (J x).card)
    (cap : (q-1)*(b+t+1) ≤ q*((J x).card-(b+t))) :
    (q-1)*(atStep J x b t).card ≤ q*(atStep J x b (t+1)).card := by
  apply scale (Nat.sub_pos_of_lt pos) _ cap
  refine rises (fun _ h => (atStep_iff.mp h).cap)
    (fun _ h _ r => atStep_iff.mpr ((atStep_iff.mp h).next r)) ?_
  exact fun _ h => (atStep_iff.mp h).cap

omit [Fintype E] in
theorem level_mono (A : Finset E) (h : S ⊆ T) : level A S ≤ level A T :=
  card_le_card (inter_subset_inter (Subset.refl A) h)

omit [Fintype E] in
theorem gain (u : S ⊆ T) (v : T \ S ⊆ A) {B : Finset E}
    (small : (A ∩ B).card ≤ 1) : level B T ≤ level B S + 1 := by
  have a : (B ∩ T) \ (B ∩ S) ⊆ A ∩ B := by
    intro e h
    obtain ⟨d,g⟩ := mem_sdiff.mp h
    obtain ⟨i,j⟩ := mem_inter.mp d
    exact mem_inter.mpr ⟨v (mem_sdiff.mpr ⟨j,fun s => g (mem_inter.mpr ⟨i,s⟩)⟩),i⟩
  have i := card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl B) u)
  have p := (card_le_card a).trans small
  unfold level
  omega

def Thin (J : V → Finset E) := ∀ ⦃x y⦄, x ≠ y → (J x ∩ J y).card ≤ 1

omit [Fintype E] in
theorem Raised.gap (h : Raised J x b t T) (s : Thin J) (n : y ≠ x) :
    level (J y) T + t ≤ level (J x) T + 1 := by
  obtain ⟨_,⟨d,_⟩,_,u,v,g⟩ := h
  have i := gain u v (s n.symm)
  specialize d y
  omega

omit [Fintype E] in
theorem Raised.runner (h : Raised J x b t T) :
    ∃ y ≠ x, level (J x) T ≤ level (J y) T + t := by
  obtain ⟨_,⟨_,y,n,d⟩,_,u,_,g⟩ := h
  have i := level_mono (J y) u
  exact ⟨y,n,by omega⟩

omit [Fintype E] in
theorem Raised.same (s : Thin J) {i j : ℕ} (h : Raised J x b (2*i+2) T)
    (p : Raised J y b (2*j+2) T) : x = y ∧ i = j := by
  have e : x = y := by
    by_contra r
    have m := h.gap s (Ne.symm r)
    have n := p.gap s r
    omega
  subst y
  obtain ⟨z,v,u⟩ := h.runner
  obtain ⟨w,a,d⟩ := p.runner
  have m := h.gap s a
  have n := p.gap s v
  exact ⟨rfl,by omega⟩

end DegreeRace

end Xu.UGraph
