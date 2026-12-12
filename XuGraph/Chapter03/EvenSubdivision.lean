import XuGraph.Chapter03.DualMinors
import XuGraph.Chapter03.MinorSubdivision

namespace Xu.UGraph
open Finset Pieces
open scoped Classical
noncomputable section
variable {V E : Type*} (G : UGraph V E) (S : Set E) (A : Finset (Pieces S))

theorem mid_degree [DecidableEq (V ⊕ ↥S)] (e : ↥S) :
    (G.subdivide S).degreeOn A (.inr e) =
      (if .inr (e,false) ∈ A then 1 else 0) + (if .inr (e,true) ∈ A then 1 else 0) := by
  let B : Finset (Pieces S) := {.inr (e,false),.inr (e,true)}
  have r : (G.subdivide S).degreeOn A (.inr e) =
      ∑ i ∈ B.filter (· ∈ A), multiplicity (.inr e) ((G.subdivide S).ends i) := by
    symm
    apply sum_subset (fun _ h => (mem_filter.mp h).2)
    rintro (i|⟨j,_|_⟩) m n
    · simp [subdivide,partStart,partFinish,multiplicity]
    · have d : j ≠ e := fun h => n (mem_filter.mpr ⟨by simp [B,h],m⟩)
      simp [subdivide,partStart,partFinish,multiplicity,d]
    have d : j ≠ e := fun h => n (mem_filter.mpr ⟨by simp [B,h],m⟩)
    simp [subdivide,partStart,partFinish,multiplicity,d]
  rw [r,sum_filter,sum_pair (show (Sum.inr (e,false) : Pieces S) ≠ .inr (e,true) by simp)]
  simp [subdivide,partStart,partFinish,multiplicity]

theorem paired [DecidableEq (V ⊕ ↥S)] (a : (G.subdivide S).EvenOn A) (e : ↥S) :
    .inr (e,false) ∈ A ↔ .inr (e,true) ∈ A := by
  have b := a (.inr e)
  rw [G.mid_degree] at b
  split_ifs at b <;> simp_all

theorem all_parts (h : ∀ e : ↥S, .inr (e,false) ∈ A ↔ .inr (e,true) ∈ A)
    (i : Pieces S) : i ∈ A ↔ original i ∈ A.image original := by
  refine ⟨fun m => mem_image_of_mem _ m,?_⟩
  rintro m
  obtain ⟨j,l,p⟩ := mem_image.mp m
  rcases i with ⟨i,u⟩|⟨⟨i,u⟩,_|_⟩ <;> rcases j with ⟨j,v⟩|⟨⟨j,v⟩,_|_⟩ <;>
    change j = i at p <;> subst j <;> first | exact l | exact (u v).elim | exact (v u).elim | exact (h ⟨i,u⟩).mp l | exact (h ⟨i,u⟩).mpr l

theorem part_sum [DecidableEq V] [DecidableEq (V ⊕ ↥S)] (x : V) (e : E)
    (a : ∀ i, original i = e → i ∈ A) :
    ∑ i ∈ A.filter (fun j => original j = e),
      multiplicity (.inl x) ((G.subdivide S).ends i) = multiplicity x (G.ends e) := by
  rw [← G.at_pair e]
  by_cases h : e ∈ S
  · let f : ↥S := ⟨e,h⟩
    have b : A.filter (fun j => original j = e) = {.inr (f,false),.inr (f,true)} := by
      ext i
      rw [mem_filter,and_iff_right_of_imp (a i)]
      rcases i with ⟨i,u⟩|⟨⟨i,u⟩,_|_⟩ <;> simp [original,f,Subtype.ext_iff];grind
    rw [b,sum_pair (by simp)]
    simp [f,subdivide,partStart,partFinish,multiplicity]
  let f : ↥(Sᶜ : Set E) := ⟨e,h⟩
  have b : A.filter (fun j => original j = e) = {.inl f} := by
    ext i
    rw [mem_filter,and_iff_right_of_imp (a i)]
    rcases i with ⟨i,u⟩|⟨⟨i,u⟩,_|_⟩ <;> simp [original,f,Subtype.ext_iff] <;> grind
  rw [b,sum_singleton]
  simp [f,subdivide,partStart,partFinish,multiplicity]

theorem even_parts [DecidableEq V] [DecidableEq (V ⊕ ↥S)] :
    (G.subdivide S).EvenOn A ↔ ∃ C, G.EvenOn C ∧ ∀ i, i ∈ A ↔ original i ∈ C := by
  have eq (C : Finset E) (h : ∀ i, i ∈ A ↔ original i ∈ C) (x : V) :
      (G.subdivide S).degreeOn A (.inl x) = G.degreeOn C x := by
    unfold degreeOn
    rw [← sum_fiberwise_of_maps_to (g := original) (t := C) (fun i => (h i).mp)]
    exact sum_congr rfl fun e m => G.part_sum S A x e (fun i t => (h i).mpr (t.symm ▸ m))
  constructor
  · intro a
    have k := all_parts S A (G.paired S A a)
    exact ⟨A.image original,fun x => eq _ k x ▸ a (.inl x),k⟩
  rintro ⟨C,b,h⟩ (x|i)
  · rw [eq _ h];exact b x
  simp only [G.mid_degree,h,original]
  exact ⟨_,rfl⟩

end
end Xu.UGraph
