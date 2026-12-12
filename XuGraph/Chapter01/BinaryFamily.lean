import XuGraph.Chapter01.Cube
import XuGraph.Chapter01.EulerPartition

namespace Xu.BinaryFamily
open Finset
open scoped symmDiff
variable {E : Type*} [DecidableEq E] {F : Finset E → Prop} {e : E} {X : Finset E}

def Closed (F : Finset E → Prop) := ∀ ⦃A B⦄, F A → F B → F (A ∆ B)

def MinimalAt (F : Finset E → Prop) (e : E) (A : Finset E) :=
  F A ∧ e ∈ A ∧ ∀ B ⊆ A, F B → e ∈ B → B = A

noncomputable def solutions (F : Finset E → Prop) (e : E) (X : Finset E) := by
  classical
  exact X.powerset.filter (fun A => F A ∧ e ∈ A)

noncomputable def atoms (F : Finset E → Prop) (e : E) (X : Finset E) := by
  classical
  exact X.powerset.filter (MinimalAt F e)

theorem solution_mem {A : Finset E} :
    A ∈ solutions F e X ↔ A ⊆ X ∧ F A ∧ e ∈ A := by
  simp [solutions]

omit [DecidableEq E] in
theorem atom_mem {A : Finset E} :
    A ∈ atoms F e X ↔ A ⊆ X ∧ MinimalAt F e A := by
  simp [atoms]

theorem toggle_even (S : Finset (Finset E)) (T : Finset E) (ne : T.Nonempty)
    (h : ∀ A ∈ S, A ∆ T ∈ S) : Even #S := by
  obtain ⟨i,m⟩ := ne
  have toggle (A : Finset E) : i ∈ A ∆ T ↔ i ∉ A := by simp [mem_symmDiff,m]
  have eq : #(S.filter (i ∈ ·)) = #(S.filter (i ∉ ·)) := by
    apply card_bij (fun A _ => A ∆ T)
    · intro A ha
      obtain ⟨a,b⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h _ a,fun n => (toggle A).mp n b⟩
    · intro A _ B _ eq
      simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ T) eq
    intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    exact ⟨A ∆ T,mem_filter.mpr ⟨h _ a,(toggle A).mpr b⟩,symmDiff_symmDiff_cancel_right _ _⟩
  rw [← card_filter_add_card_filter_not (s := S) (i ∈ ·),eq]
  exact ⟨_,rfl⟩

theorem upper_even (closed : Closed F) (fx : F X) (ex : e ∈ X) {B : Finset E}
    (fb : F B) (eb : e ∈ B) (lt : B ⊂ X) (Z : Finset E) (sub : Z ⊆ B) :
    Even #((solutions F e X).filter (Z ⊆ ·)) := by
  obtain ⟨i,mi,out⟩ := (ssubset_iff_of_subset lt.1).mp lt
  refine toggle_even _ (X ∆ B) ⟨i,mem_symmDiff.mpr (.inl ⟨mi,out⟩)⟩ ?_
  intro A ma
  obtain ⟨sa,za⟩ := mem_filter.mp ma
  obtain ⟨ax,fa,ea⟩ := solution_mem.mp sa
  refine mem_filter.mpr ⟨solution_mem.mpr ⟨?_,closed fa (closed fx fb),?_⟩,?_⟩
  · intro j h
    rcases mem_symmDiff.mp h with h|h
    · exact ax h.1
    rcases mem_symmDiff.mp h.1 with h|h
    · exact h.1
    exact lt.1 h.1
  · simp [mem_symmDiff,ex,ea,eb]
  intro j h
  have jb := sub h
  have jx := lt.1 jb
  have ja := za h
  simp [mem_symmDiff,jb,jx,ja]

theorem odd_atoms (closed : Closed F) (fx : F X) (ex : e ∈ X) : Odd #(atoms F e X) := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases minimal : MinimalAt F e X
    · have eq : atoms F e X = {X} := by
        ext A
        rw [atom_mem,mem_singleton]
        exact ⟨fun h => minimal.2.2 A h.1 h.2.1 h.2.2.1,by rintro rfl;exact ⟨subset_rfl,minimal⟩⟩
      rw [eq,card_singleton]
      exact odd_one
    have proper : ∃ B, F B ∧ e ∈ B ∧ B ⊂ X := by
      by_contra no
      exact minimal ⟨fx,ex,fun B h b m => by
        by_contra ne
        exact no ⟨B,b,m,Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩⟩⟩
    obtain ⟨B,fb,eb,lt⟩ := proper
    let S := solutions F e X
    let C := atoms F e X
    have mx : X ∈ S := solution_mem.mpr ⟨subset_rfl,fx,ex⟩
    have size : Even #S := by
      simpa only [Finset.empty_subset,filter_true] using
        upper_even closed fx ex fb eb lt ∅ (empty_subset _)
    have column (A : Finset E) (m : A ∈ C) : Even #(S.filter (A ⊆ ·)) := by
      obtain ⟨ax,ma⟩ := atom_mem.mp m
      have l : A ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨ax,fun eq => minimal (eq ▸ ma)⟩
      exact upper_even closed fx ex ma.1 ma.2.1 l A subset_rfl
    have row (Y : Finset E) (m : Y ∈ S) : C.filter (· ⊆ Y) = atoms F e Y := by
      have sub := (solution_mem.mp m).1
      ext A
      rw [mem_filter,show C = atoms F e X from rfl,atom_mem,atom_mem]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨Subset.trans a.1 sub,a.2⟩,a.1⟩⟩
    have total : Even (∑ Y ∈ S, #(atoms F e Y)) := by
      have dbl : (∑ Y ∈ S, #(atoms F e Y)) = ∑ A ∈ C, #(S.filter (A ⊆ ·)) := by
        rw [sum_congr rfl (fun Y h => congrArg card (row Y h).symm)]
        simp only [card_filter]
        rw [sum_comm]
      rw [dbl,even_sum_iff_even_card_odd]
      have none : C.filter (fun A => Odd #(S.filter (A ⊆ ·))) = ∅ :=
        eq_empty_of_forall_notMem fun A m =>
          (Nat.not_even_iff_odd.mpr (mem_filter.mp m).2) (column A (mem_filter.mp m).1)
      rw [none,card_empty]
      exact ⟨0,rfl⟩
    have others : (S.erase X).filter (fun Y => Odd #(atoms F e Y)) = S.erase X := by
      refine filter_true_of_mem ?_
      intro Y m
      obtain ⟨ne,my⟩ := mem_erase.mp m
      obtain ⟨sub,fy,ey⟩ := solution_mem.mp my
      exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) fy ey
    rw [← sum_erase_add _ _ mx,Nat.even_add,even_sum_iff_even_card_odd,others] at total
    rw [← card_erase_add_one mx,Nat.even_add_one] at size
    exact Nat.not_even_iff_odd.mp (mt total.mpr size)

end Xu.BinaryFamily
