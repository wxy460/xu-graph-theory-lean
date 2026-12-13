import XuGraph.Chapter04.EdgeMenger

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {x y : V} {S T : Set V}

def exclusive (F : Finset (Set V)) (S : Set V) :=
  {v ∈ S | ∀ T ∈ F, v ∈ T → S = T}

def maximalSets [Fintype V] (P : Set V → Prop) : Finset (Set V) :=
  univ.filter (fun S => P S ∧ ∀ T, P T → S ⊆ T → S = T)

theorem maximal_mem [Fintype V] {P : Set V → Prop} :
    S ∈ maximalSets P ↔ P S ∧ ∀ T, P T → S ⊆ T → S = T := by simp [maximalSets]

theorem maximal_cover [Fintype V] {P : Set V → Prop} (h : P S) :
    ∃ T ∈ maximalSets P, S ⊆ T := by
  obtain ⟨T,m,t⟩ := (univ.filter (fun T : Set V => P T ∧ S ⊆ T)).exists_max_image
    Set.ncard ⟨S,mem_filter.mpr ⟨mem_univ _,h,Set.Subset.rfl⟩⟩
  obtain ⟨p,u⟩ := (mem_filter.mp m).2
  exact ⟨T,maximal_mem.mpr ⟨p,fun W i j => Set.eq_of_subset_of_ncard_le j
    (t W (mem_filter.mpr ⟨mem_univ _,i,u.trans j⟩))⟩,u⟩

namespace DGraph
variable (D : DGraph V E) [Fintype E] [Fintype V]

def RegularSide (x y : V) (S : Set V) :=
  x ∉ S ∧ y ∈ S ∧ D.inSize S = D.localEdge x y

def cores (x : V) := maximalSets (fun S => ∃ y, D.RegularSide x y S)

theorem local_le_in (a : x ∉ S) (b : y ∈ S) : D.localEdge x y ≤ D.inSize S := by
  rw [← D.complement_out]
  exact D.localEdge_le a (fun n => n b)

theorem regular_side (d : x ≠ y) : ∃ S, D.RegularSide x y S := by
  obtain ⟨S,m⟩ := D.min_out_exists d
  exact ⟨Sᶜ,fun n => n m.1,m.2.1,(D.complement_in S).trans (D.min_out_eq m).symm⟩

theorem cores_cover (d : x ≠ y) : ∃ S ∈ D.cores x, y ∈ S := by
  obtain ⟨W,w⟩ := D.regular_side d
  obtain ⟨S,m,p⟩ := maximal_cover (P := fun S => ∃ v, D.RegularSide x v S) ⟨y,w⟩
  exact ⟨S,m,p w.2.1⟩

theorem cores_miss (i : S ∈ D.cores x) : x ∉ S := by
  obtain ⟨y,h⟩ := (maximal_mem.mp i).1
  exact h.1

theorem core_union {z : V} (h : D.RegularSide x y S) (u : D.RegularSide x z T)
    (m : y ∈ T) : D.RegularSide x z (S ∪ T) := by
  have b : x ∉ S ∪ T := fun f => f.elim h.1 u.1
  refine ⟨b,.inr u.2.1,le_antisymm ?_ (D.local_le_in b (.inr u.2.1))⟩
  have r := D.local_le_in (S := S ∩ T) (fun w => h.1 w.1) ⟨h.2.1,m⟩
  have a := D.submodular_in S T
  rw [h.2.2,u.2.2] at a
  omega

theorem core_private (i : S ∈ D.cores x) (h : D.RegularSide x y S) :
    y ∈ exclusive (D.cores x) S := by
  refine ⟨h.2.1,fun T j m => ?_⟩
  obtain ⟨z,u⟩ := (maximal_mem.mp j).1
  have a := (maximal_mem.mp j).2 (S ∪ T) ⟨z,D.core_union h u m⟩ Set.subset_union_right
  exact (maximal_mem.mp i).2 T ⟨z,u⟩ (fun v b => a.symm ▸ (show v ∈ S ∪ T from .inl b))

theorem private_bound (i : S ∈ D.cores x)
    (symm : ∀ a b, Chain.eta D.step a b = Chain.eta D.step b a) :
    D.inSize S ≤ D.outSize (exclusive (D.cores x) S) := by
  obtain ⟨y,h⟩ := (maximal_mem.mp i).1
  have d : x ≠ y := fun eq => h.1 (eq.symm ▸ h.2.1)
  rw [h.2.2,← D.edge_menger d,symm,D.edge_menger d.symm]
  exact D.localEdge_le (D.core_private i h) (fun m => h.1 m.1)

end DGraph
end
end Xu
