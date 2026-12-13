import XuGraph.Chapter03.DMPFrame

namespace Xu.DMP
open Set
variable {α : Type*} {F : Set Route} {X : α → Set ℕ} {φ : α → Route} {r s : Route}

structure Fits (F : Set Route) (X : α → Set ℕ) (φ : α → Route) : Prop where
  mem : ∀ i, φ i ∈ F
  sits : ∀ i, X i ⊆ nodes (φ i)
  pair : ∀ i j, i ≠ j → φ i = φ j → Compatible (φ i) (X i) (X j)

theorem Frame.mixed (w : Frame F) (a : r ∈ F) (b : s ∈ F) (ne : r ≠ s)
    {U V : Set ℕ} (i : U ⊆ nodes r) (j : U ⊆ nodes s) (k : V ⊆ nodes s) (l : ¬V ⊆ nodes r)
    (g : ∃ t ∈ F, t ≠ s ∧ V ⊆ nodes t) : Compatible s U V := by
  obtain ⟨t,m,n,h⟩ := g
  exact Compatible.mono (w.triple b a m ne.symm n.symm (by rintro rfl; contradiction))
    (subset_inter j i) (subset_inter k h)

theorem Fits.exchange (w : Frame F) (h : Fits F X φ) (z : α) (b : s ∈ F)
    (m : X z ⊆ nodes s)
    (free : φ z ≠ s → ∀ i, ∃ t ∈ F, t ≠ φ i ∧ X i ⊆ nodes t) :
    ∃ ψ, Fits F X ψ ∧ ψ z = s := by
  classical
  by_cases eq : φ z = s
  · exact ⟨φ,h,eq⟩
  let r := φ z
  have a : r ∈ F := h.mem z
  have ne : r ≠ s := eq
  let ψ (i : α) := if φ i = r ∧ X i ⊆ nodes s then s
    else if φ i = s ∧ X i ⊆ nodes r then r else φ i
  have desc (i : α) :
      (ψ i = φ i ∧ (φ i = r → ¬ X i ⊆ nodes s) ∧ (φ i = s → ¬ X i ⊆ nodes r)) ∨
      (ψ i = s ∧ φ i = r ∧ X i ⊆ nodes s) ∨ (ψ i = r ∧ φ i = s ∧ X i ⊆ nodes r) := by
    dsimp only [ψ];split
    · exact .inr (.inl ⟨rfl,by assumption⟩)
    split
    · exact .inr (.inr ⟨rfl,by assumption⟩)
    exact .inl ⟨rfl,by grind,by grind⟩
  have mem (i : α) : ψ i ∈ F ∧ X i ⊆ nodes (ψ i) := by
    rcases desc i with ⟨k,_⟩|⟨k,_,v⟩|⟨k,_,v⟩
    · rw [k];exact ⟨h.mem i,h.sits i⟩
    · rw [k];exact ⟨b,v⟩
    rw [k];exact ⟨a,v⟩
  have mix (i j : α) (e : ψ i = ψ j) (d : ψ i ≠ φ i) (f : ψ j = φ j) :
      Compatible (ψ i) (X i) (X j) := by
    have k : ψ i = φ j := e.trans f
    have l := desc j
    have v := h.sits i
    have q := h.sits j
    have u := free eq j
    rcases desc i with ⟨g,_⟩|⟨g,p,t⟩|⟨g,p,t⟩
    · contradiction
    · have y : φ j = s := k.symm.trans g
      have o : ¬ X j ⊆ nodes r := by grind
      rw [g];rw [p] at v;rw [y] at q u
      exact w.mixed a b ne v t q o u
    have y : φ j = r := k.symm.trans g
    have o : ¬ X j ⊆ nodes s := by grind
    rw [g];rw [p] at v;rw [y] at q u
    exact w.mixed b a ne.symm v t q o u
  refine ⟨ψ,⟨fun i => (mem i).1,fun i => (mem i).2,?_⟩,if_pos ⟨rfl,m⟩⟩
  intro i j d e
  by_cases y : φ i = φ j
  · exact (h.pair i j d y).change (w.agree (h.mem i) (mem i).1) (h.sits i)
      (y.symm ▸ h.sits j) (mem i).2 (e.symm ▸ (mem j).2)
  have di := desc i
  have dj := desc j
  by_cases k : ψ i = φ i
  · rw [e];exact (mix j i e.symm (by grind) k).symm
  exact mix i j e k (by grind)

end Xu.DMP
