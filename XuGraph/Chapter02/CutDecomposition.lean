import XuGraph.Chapter02.FundamentalBonds
import XuGraph.Chapter02.ForestExamples

namespace Xu
open Finset
open scoped symmDiff

namespace Bondy
variable {X I : Type*} (A : I → Set X)

theorem test_question (answers : Fin 10 → Set (Fin 10)) (different : Function.Injective answers) :
    ∃ q, Function.Injective (erase answers q) :=
  erase_injective answers different le_rfl

def includeItem (x : X) (i : I) := A i ∪ {x}

theorem include_injective [Fintype I] [Fintype X] [Nonempty X] (inj : Function.Injective A)
    (le : Fintype.card I ≤ Fintype.card X) : ∃ x, Function.Injective (includeItem A x) := by
  classical
  obtain ⟨x,h⟩ := erase_injective A inj le
  refine ⟨x,fun i j eq => h ?_⟩
  ext y
  by_cases e : y = x
  · simp [erase,e]
  have a := Set.ext_iff.mp eq y
  simpa [erase,includeItem,e] using a

end Bondy

namespace UGraph
variable {V E : Type*} (G : UGraph V E) {B C : Finset E}

theorem cut_partition (cut : G.CutEdges B) :
    ∃ parts : Finset (Finset E), (∀ A ∈ parts, G.Bond A ∧ A ⊆ B) ∧
      ∀ e ∈ B, ∃! A, A ∈ parts ∧ e ∈ A := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases ne : B.Nonempty
    · obtain ⟨A,sub,b⟩ := G.cut_has_bond ⟨cut,ne⟩
      have lt : B \ A ⊂ B := by
        obtain ⟨a,m⟩ := b.1.2
        exact ⟨sdiff_subset,fun le => (mem_sdiff.mp (le (sub m))).2 m⟩
      have eq : B \ A = B ∆ A := by
        ext e
        rw [mem_sdiff,mem_symmDiff]
        exact ⟨Or.inl,fun h => h.resolve_right fun p => p.2 (sub p.1)⟩
      obtain ⟨parts,h,c⟩ := ih (B \ A) lt (eq.symm ▸ G.cuts_closed cut b.1.1)
      refine ⟨insert A parts,?_,?_⟩
      · intro D m
        rcases mem_insert.mp m with rfl|m
        · exact ⟨b,sub⟩
        exact ⟨(h D m).1,(h D m).2.trans sdiff_subset⟩
      intro e me
      by_cases a : e ∈ A
      · refine ⟨A,⟨mem_insert_self _ _,a⟩,?_⟩
        rintro D ⟨m,d⟩
        exact (mem_insert.mp m).resolve_right fun t => (mem_sdiff.mp ((h D t).2 d)).2 a
      obtain ⟨D,⟨m,n⟩,u⟩ := c e (mem_sdiff.mpr ⟨me,a⟩)
      refine ⟨D,⟨mem_insert_of_mem m,n⟩,?_⟩
      rintro T ⟨t,v⟩
      exact u T ⟨(mem_insert.mp t).resolve_left (fun r => a (r ▸ v)),v⟩
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨∅,by simp⟩

theorem bond_difference [DecidableEq E] (b : G.Bond B) (c : G.Bond C) (ne : B ≠ C) :
    G.IsCut (B ∆ C) ∧ ∃ A ⊆ B ∆ C, G.Bond A := by
  have cut : G.IsCut (B ∆ C) := by
    refine ⟨G.cuts_closed b.1.1 c.1.1,?_⟩
    by_contra h
    apply ne
    ext e
    by_contra n
    exact h ⟨e,by rw [mem_symmDiff];tauto⟩
  exact ⟨cut,G.cut_has_bond cut⟩

theorem bond_same [DecidableEq E] (B : Finset E) : ¬ G.IsCut (B ∆ B) := by
  rintro ⟨_,e,m⟩
  rw [mem_symmDiff] at m
  tauto

variable [DecidableEq E] [DecidableEq V]

def cycleSum (parts : List (Finset E)) : Finset E := parts.foldr (· ∆ ·) ∅

theorem cycle_sum_even (parts : List (Finset E))
    (cycles : ∀ C ∈ parts, Chain.CycleEdges G.step C) : G.EvenOn (cycleSum parts) := by
  induction parts with
  | nil => simp [EvenOn,degreeOn,cycleSum]
  | cons A l ih =>
    exact G.evenOn_closed (G.cycle_degree (cycles A List.mem_cons_self)).1
      (ih fun _ m => cycles _ (List.mem_cons_of_mem _ m))

theorem fundamental_sum {F : Finset E} (h : G.SpanningTree F) (f : E → Finset E)
    (c : ∀ e ∉ F, Chain.CycleEdges G.step (f e) ∧ f e ⊆ insert e F)
    (order : List E) (all : ∀ e, e ∈ order ↔ e ∉ F) (nd : order.Nodup) :
    G.EvenOn (cycleSum (order.map f)) ∧
      ∀ e ∉ F, e ∈ cycleSum (order.map f) := by
  constructor
  · apply G.cycle_sum_even
    intro C m
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp m
    exact (c e ((all e).mp n)).1
  intro e out
  have iff (l : List E) (sub : l ⊆ order) (t : l.Nodup) :
      e ∈ cycleSum (l.map f) ↔ e ∈ l := by
    induction l with
    | nil => simp [cycleSum]
    | cons a l ih =>
      change e ∈ f a ∆ cycleSum (l.map f) ↔ _
      have s := c a ((all a).mp (sub List.mem_cons_self))
      have step : e ∈ f a ↔ e = a := by
        refine ⟨fun m => (mem_insert.mp (s.2 m)).resolve_right out,?_⟩
        rintro rfl
        exact G.cycle_insertion h.2 s.1 s.2
      rw [mem_symmDiff,step,ih (fun _ u => sub (List.mem_cons_of_mem _ u))
        (List.nodup_cons.mp t).2,List.mem_cons]
      have ne : e = a → e ∉ l := fun eq => eq.symm ▸ (List.nodup_cons.mp t).1
      tauto
  exact (iff order (List.Subset.refl _) nd).mpr ((all e).mpr out)

end UGraph
end Xu
