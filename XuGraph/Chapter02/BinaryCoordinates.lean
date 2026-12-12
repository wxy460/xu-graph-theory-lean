import XuGraph.Chapter02.CutDecomposition

namespace Xu.UGraph
open Finset
open scoped symmDiff
variable {V E : Type*} (G : UGraph V E) [DecidableEq E]

theorem cut_sum (l : List (Finset E)) (h : ∀ B ∈ l, G.CutEdges B) :
    G.CutEdges (cycleSum l) := by
  induction l with
  | nil =>
    refine ⟨∅,fun e => ?_⟩
    simp [cycleSum,cut,between]
  | cons B l ih =>
    exact G.cuts_closed (h _ List.mem_cons_self) (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem combination_membership (A S : Finset E) (f : E → Finset E)
    (unit : ∀ i ∈ A, ∀ j ∈ A, j ∈ f i ↔ j = i) :
    ∀ e ∈ A, e ∈ cycleSum ((S ∩ A).toList.map f) ↔ e ∈ S := by
  intro e a
  have claim (l : List E) (sub : ∀ i ∈ l, i ∈ A) (nd : l.Nodup) :
      e ∈ cycleSum (l.map f) ↔ e ∈ l := by
    induction l with
    | nil => simp [cycleSum]
    | cons i l ih =>
      obtain ⟨n,t⟩ := List.nodup_cons.mp nd
      change e ∈ f i ∆ cycleSum (l.map f) ↔ _
      rw [mem_symmDiff,unit i (sub _ List.mem_cons_self) e a,
        ih (fun _ m => sub _ (List.mem_cons_of_mem _ m)) t,List.mem_cons]
      have ne : e = i → e ∉ l := fun eq => eq.symm ▸ n
      tauto
  rw [claim _ (fun _ m => (mem_inter.mp (mem_toList.mp m)).2) (nodup_toList _),
    mem_toList,mem_inter,and_iff_left a]

variable {F : Finset E} [Finite V] [Fintype E]

theorem bond_expansion (h : G.SpanningForest F) {B : Finset E} (b : G.CutEdges B) :
    ∃ f : E → Finset E, (∀ i ∈ F, G.Bond (f i) ∧ f i ⊆ insert i Fᶜ) ∧
      B = cycleSum ((B ∩ F).toList.map f) := by
  classical
  choose! f t using fun i (m : i ∈ F) => (G.fundamental_bond h m).exists
  refine ⟨f,t,G.unique_cut_on h b (G.cut_sum _ ?_) (fun i m => ?_)⟩
  · intro A a
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    exact (t i (mem_inter.mp (mem_toList.mp u)).2).1.1.1
  apply (combination_membership F B f ?_ i m).symm
  intro u k v n
  have r := t u k
  refine ⟨fun w => (mem_insert.mp (r.2 w)).resolve_right (fun d => mem_compl.mp d n),?_⟩
  rintro rfl
  exact G.bond_insertion h r.1 r.2

theorem cycle_expansion [DecidableEq V] (h : G.SpanningForest F) {C : Finset E}
    (c : Chain.CycleEdges G.step C) :
    ∃ f : E → Finset E, (∀ i ∉ F, Chain.CycleEdges G.step (f i) ∧ f i ⊆ insert i F) ∧
      C = cycleSum ((C \ F).toList.map f) := by
  classical
  choose! f t using fun i (m : i ∉ F) => (G.fundamental_cycle h m).exists
  refine ⟨f,t,G.unique_even_on h.1 (G.cycle_degree c).1 (G.cycle_sum_even _ ?_) (fun i m => ?_)⟩
  · intro A a
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    exact (t i (mem_sdiff.mp (mem_toList.mp u)).2).1
  have eq : C \ F = C ∩ Fᶜ := by ext v; simp
  rw [eq]
  apply (combination_membership Fᶜ C f ?_ i (mem_compl.mpr m)).symm
  intro u k v n
  have r := t u (mem_compl.mp k)
  refine ⟨fun w => (mem_insert.mp (r.2 w)).resolve_right (mem_compl.mp n),?_⟩
  rintro rfl
  exact G.cycle_insertion h.1 r.1 r.2

end Xu.UGraph
