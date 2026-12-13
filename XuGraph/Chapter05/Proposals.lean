import XuGraph.Chapter05.WeightedBoard
import XuGraph.Chapter05.AssignmentShift
import Mathlib.Data.List.MinMax

namespace Xu.Assignment.Deferred

open Finset
variable {n : ℕ} {W : Type*} [LinearOrder W]
variable {l r : Board n W} {A M : Finset (Edge n)} {e : Edge n}

def options (A M : Finset (Edge n)) :=
  (allEdges n).filter fun e => decide (e ∉ A ∧ e.1 ∉ M.image Prod.fst)

def propose (l : Board n W) (A M : Finset (Edge n)) :=
  (options A M).argmax fun e => l e.1 e.2

def Passed (r : Board n W) (M : Finset (Edge n)) (e : Edge n) :=
  ∃ f ∈ M, f.2 = e.2 ∧ r e.1 e.2 ≤ r f.1 f.2

instance : Decidable (Passed r M e) := by unfold Passed; infer_instance

def respond (r : Board n W) (M : Finset (Edge n)) (e : Edge n) :=
  if Passed r M e then M else insert e (M.filter fun f => f.2 ≠ e.2)

def Blocks (l r : Board n W) (p : Fin n → Fin n) (x z : Fin n) :=
  l x (p x) < l x (p z) ∧ r z (p z) < r x (p z)

instance {p : Fin n → Fin n} {x z : Fin n} :
    Decidable (Blocks l r p x z) := by unfold Blocks;infer_instance

def Stable (l r : Board n W) (p : Fin n → Fin n) :=
  IsDiagonal p ∧ ∀ x z, ¬ Blocks l r p x z

theorem option_mem :
    e ∈ options A M ↔ e ∉ A ∧ e.1 ∉ M.image Prod.fst := by
  rcases e with ⟨x,y⟩
  simp [options,allEdges]

theorem proposed (u : propose l A M = some e) :
    e ∉ A ∧ e.1 ∉ M.image Prod.fst ∧
      ∀ j, (e.1,j) ∉ A → l e.1 j ≤ l e.1 e.2 := by
  have m : e ∈ propose l A M := u
  obtain ⟨a,b⟩ := option_mem.mp (List.argmax_mem m)
  exact ⟨a,b,fun _ t => List.le_of_mem_argmax (f := fun z : Edge n => l z.1 z.2)
    (option_mem.mpr ⟨t,b⟩) m⟩

theorem passed_after (r : Board n W) (M : Finset (Edge n)) (e : Edge n) :
    Passed r (respond r M e) e := by
  rw [respond]
  split
  · assumption
  exact ⟨e,mem_insert_self ..,rfl,le_rfl⟩

theorem passed_mono (e : Edge n) {a} (h : Passed r M a) :
    Passed r (respond r M e) a := by
  rw [respond]
  split
  · exact h
  rename_i q
  obtain ⟨f,m,d,k⟩ := h
  by_cases w : f.2 = e.2
  · have b : r f.1 f.2 ≤ r e.1 e.2 := le_of_not_ge fun c => q ⟨f,m,w,c⟩
    exact ⟨e,mem_insert_self ..,w.symm.trans d,k.trans b⟩
  exact ⟨f,mem_insert_of_mem (mem_filter.mpr ⟨m,w⟩),d,k⟩

variable [NeZero n]

structure Valid (l r : Board n W) (A M : Finset (Edge n)) : Prop where
  free : (net n).FreeEdges (↑M)
  tried : M ⊆ A
  left : ∀ a ∈ A, ∀ j, (a.1,j) ∉ A → l a.1 j ≤ l a.1 a.2
  right : ∀ a ∈ A, Passed r M a

theorem initial (l r : Board n W) : Valid l r ∅ ∅ := by
  refine ⟨?_,Subset.rfl,by simp,by simp⟩
  simp [Ports.free,net]

theorem extend_free (h : (net n).FreeEdges (↑M)) (v : e.1 ∉ M.image Prod.fst) :
    (net n).FreeEdges (↑(respond r M e)) := by
  rw [respond]
  split
  · exact h
  rw [Ports.free] at h ⊢
  have keep (g : Edge n → Fin n) (inj : Set.InjOn g ↑M)
      (d : ∀ a ∈ M, a.2 ≠ e.2 → g a ≠ g e) :
      Set.InjOn g (↑(insert e (M.filter fun f => f.2 ≠ e.2)) : Set _) := by
    intro a u b w k
    simp only [mem_coe,mem_insert,mem_filter] at u w
    rcases u with rfl|⟨i,j⟩ <;> rcases w with rfl|⟨s,t⟩
    · rfl
    · exact (d _ s t k.symm).elim
    · exact (d _ i j k).elim
    exact inj i s k
  exact ⟨keep _ h.1 fun f m _ t => v (mem_image.mpr ⟨f,m,t⟩),keep _ h.2 fun _ _ t => t⟩

theorem Valid.step (h : Valid l r A M) (u : propose l A M = some e) :
    Valid l r (insert e A) (respond r M e) := by
  obtain ⟨_,v,k⟩ := proposed u
  refine ⟨extend_free h.free v,?_,?_,?_⟩
  · intro a ma
    rw [respond] at ma
    split at ma
    · exact mem_insert_of_mem (h.tried ma)
    exact (insert_subset_insert e (Subset.trans (filter_subset _ _) h.tried)) ma
  · intro a m j t
    have w : (a.1,j) ∉ A := fun b => t (mem_insert_of_mem b)
    rcases mem_insert.mp m with rfl|q
    · exact k j w
    exact h.left a q j w
  intro a m
  rcases mem_insert.mp m with rfl|q
  · exact passed_after _ _ _
  exact passed_mono e (h.right a q)

end Xu.Assignment.Deferred
