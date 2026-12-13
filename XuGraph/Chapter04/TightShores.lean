import XuGraph.Chapter02.CutSize

namespace Xu.Quota
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {g : Finset V → ℕ} {b : V → ℕ}
  {m : ℕ} {S T : Finset V} {x y : V}

def Crossing (g : Finset V → ℕ) :=
  ∀ S T, (S ∩ T).Nonempty → (S ∪ T)ᶜ.Nonempty → g S + g T ≤ g (S ∩ T) + g (S ∪ T)

def Feasible (g : Finset V → ℕ) (m : ℕ) (b : V → ℕ) :=
  (∑ v, b v) = 2*m ∧ ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 2 * g S ≤ ∑ v ∈ S, b v

def Tight (g : Finset V → ℕ) (b : V → ℕ) (S : Finset V) :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ (∑ v ∈ S, b v) = 2 * g S

def Shore (g : Finset V → ℕ) (b : V → ℕ) (S : Finset V) :=
  S = univ ∨ Tight g b S ∨ Tight g b Sᶜ

theorem Tight.uncross (c : Crossing g) (f : Feasible g m b) (s : Tight g b S)
    (t : Tight g b T) (i : (S ∩ T).Nonempty) (j : (S ∪ T)ᶜ.Nonempty) :
    Tight g b (S ∩ T) ∧ Tight g b (S ∪ T) := by
  have l : (S ∩ T)ᶜ.Nonempty := s.2.1.mono (compl_subset_compl.mpr inter_subset_left)
  have r : (S ∪ T).Nonempty := s.1.mono subset_union_left
  have a := f.2 _ i l
  have d := f.2 _ r j
  have u : (∑ v ∈ S ∪ T, b v) + ∑ v ∈ S ∩ T, b v =
      (∑ v ∈ S, b v) + ∑ v ∈ T, b v := sum_union_inter
  have w := c S T i j
  rw [s.2.2,t.2.2] at u
  exact ⟨⟨i,l,by omega⟩,r,j,by omega⟩

theorem Shore.parity (f : Feasible g m b) (a : Shore g b S) : 2 ∣ ∑ v ∈ S, b v := by
  rcases a with rfl|a|a
  · exact ⟨m,f.1⟩
  · exact ⟨_,a.2.2⟩
  have h := sum_add_sum_compl S b
  rw [a.2.2,f.1] at h
  omega

theorem Shore.split (c : Crossing g) (f : Feasible g m b) (a : Shore g b S)
    (t : Tight g b T) (i : x ∈ S) (j : y ∈ S) (h : x ∈ T) (k : y ∉ T) :
    ∃ R ⊂ S, Shore g b R ∧ (x ∈ R ∨ y ∈ R) := by
  have inside (sub : T ⊆ S) : ∃ R ⊂ S, Shore g b R ∧ (x ∈ R ∨ y ∈ R) :=
    ⟨T,⟨sub,fun q => k (q j)⟩,.inr (.inl t),.inl h⟩
  rcases a with rfl|a|a
  · exact inside (subset_univ _)
  · by_cases d : (S ∪ T)ᶜ.Nonempty
    · have z := mem_inter.mpr ⟨i,h⟩
      exact ⟨_,⟨inter_subset_left,fun q => k (mem_inter.mp (q j)).2⟩,
        .inr (.inl (Tight.uncross c f a t ⟨_,z⟩ d).1),.inl z⟩
    have sub : Tᶜ ⊆ S := by
      intro v l
      by_contra p
      exact d ⟨v,mem_compl.mpr (fun e => (mem_union.mp e).elim p (mem_compl.mp l))⟩
    exact ⟨Tᶜ,⟨sub,fun q => mem_compl.mp (q i) h⟩,.inr (.inr (by rwa [compl_compl])),.inr (mem_compl.mpr k)⟩
  by_cases d : (Sᶜ ∩ T).Nonempty
  · have z : y ∈ (Sᶜ ∪ T)ᶜ := by simp [j,k]
    have sub : (Sᶜ ∪ T)ᶜ ⊆ S := fun _ l => by
      by_contra p
      exact mem_compl.mp l (mem_union_left _ (mem_compl.mpr p))
    have p := (Tight.uncross c f a t d ⟨_,z⟩).2
    exact ⟨_,⟨sub,fun q => mem_compl.mp (q i) (mem_union_right _ h)⟩,
      .inr (.inr (by rwa [compl_compl])),.inr z⟩
  apply inside
  intro v l
  by_contra p
  exact d ⟨_,mem_inter.mpr ⟨mem_compl.mpr p,l⟩⟩

theorem paired (c : Crossing g) (f : Feasible g m b) (h : ∃ v, ¬2 ∣ b v) :
    ∃ x y, x ≠ y ∧ ¬2 ∣ b x ∧ ¬2 ∣ b y ∧ ∀ T, Tight g b T → x ∈ T → y ∈ T := by
  classical
  let D : Set (Finset V) := {S | Shore g b S ∧ ∃ x ∈ S, ¬2 ∣ b x}
  have start : D.Nonempty := by
    obtain ⟨v,o⟩ := h
    exact ⟨univ,.inl rfl,v,mem_univ _,o⟩
  obtain ⟨A,⟨a,x,i,p⟩,small⟩ := (Set.toFinite D).exists_minimal start
  have other : ∃ y ∈ A.erase x, ¬2 ∣ b y := by
    by_contra! no
    have z := Finset.dvd_sum no
    have u := a.parity f
    rw [← add_sum_erase A b i] at u
    omega
  obtain ⟨y,j,q⟩ := other
  obtain ⟨ne,k⟩ := mem_erase.mp j
  refine ⟨x,y,ne.symm,p,q,fun T t l => ?_⟩
  by_contra d
  obtain ⟨R,s,r,w⟩ := a.split c f t i k l d
  have mR : R ∈ D := ⟨r,w.elim (fun z => ⟨_,z,p⟩) (fun z => ⟨_,z,q⟩)⟩
  exact s.2 (small mR s.1)

end Xu.Quota
