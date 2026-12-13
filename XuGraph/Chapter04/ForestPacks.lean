import XuGraph.Chapter02.TreePacking
import XuGraph.Chapter02.ForestExamples

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {A B : Fin k → Finset E}
  {i : Fin k} {e f : E} {F C : Finset E}

theorem forest_swap (h : (G.onEdges F).Forest) (p : Chain.CycleEdges G.step C)
    (s : C ⊆ insert e F) (u : f ∈ C) (n : f ≠ e) :
    (G.onEdges (insert e (F.erase f))).Forest := by
  by_contra d
  rw [G.forest_no_cycle] at d
  push Not at d
  obtain ⟨H,r,q⟩ := d
  have j : H ⊆ insert e F := r.trans (insert_subset_insert e (erase_subset _ _))
  have eq : C = H := by
    apply G.unique_even_on h (G.cycle_degree p).1 (G.cycle_degree q).1
    intro a m
    constructor
    · intro l
      rw [(mem_insert.mp (s l)).resolve_right m]
      exact G.cycle_insertion h q j
    intro l
    rw [(mem_insert.mp (j l)).resolve_right m]
    exact G.cycle_insertion h p s
  have b := r (eq ▸ u : f ∈ H)
  exact (mem_erase.mp ((mem_insert.mp b).resolve_left n)).1 rfl

namespace ForestPack

def Valid (G : UGraph V E) (A : Fin k → Finset E) :=
  (∀ i, (G.onEdges (A i)).Forest) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)

def weight (A : Fin k → Finset E) := ∑ i, (A i).card

def Best (G : UGraph V E) (A : Fin k → Finset E) :=
  Valid G A ∧ ∀ B : Fin k → Finset E, Valid G B → weight B ≤ weight A

def Free (A : Fin k → Finset E) (e : E) := ∀ i, e ∉ A i

def Move (G : UGraph V E) (A B : Fin k → Finset E) :=
  Best G B ∧ ∃ e, Free A e ∧ ∀ i, B i ⊆ insert e (A i)

abbrev Reach (G : UGraph V E) := Relation.ReflTransGen (Move (k := k) G)

theorem best_exists [Fintype E] (G : UGraph V E) (k : ℕ) :
    ∃ A : Fin k → Finset E, Best G A := by
  let D := univ.filter (Valid (k := k) G)
  have n : D.Nonempty := by
    refine ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun i => G.forest_on_iff.mpr ?_,?_⟩⟩ <;> simp
  obtain ⟨A,h,s⟩ := exists_max_image D weight n
  exact ⟨A,(mem_filter.mp h).2,fun B i => s B (mem_filter.mpr ⟨mem_univ _,i⟩)⟩

theorem Valid.replace (v : Valid G A) (m : Free A e) (sub : F ⊆ insert e (A i))
    (h : (G.onEdges F).Forest) : Valid G (Function.update A i F) := by
  have d (j : Fin k) (n : j ≠ i) : Disjoint F (A j) := by
    apply disjoint_left.mpr
    intro b a c
    rcases mem_insert.mp (sub a) with rfl|l
    · exact m _ c
    exact disjoint_left.mp (v.2 _ _ n.symm) l c
  constructor
  · intro j
    by_cases n : j = i
    · subst j;rwa [Function.update_self]
    rw [Function.update_of_ne n]
    exact v.1 _
  intro j l ne
  by_cases n : j = i
  · subst j
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact d _ ne.symm
  rw [Function.update_of_ne n]
  by_cases t : l = i
  · subst l
    rw [Function.update_self]
    exact (d _ n).symm
  rw [Function.update_of_ne t]
  exact v.2 _ _ ne

theorem weight_update (A : Fin k → Finset E) (i : Fin k) (F : Finset E) :
    weight (Function.update A i F) + (A i).card = weight A + F.card := by
  have eq : ∑ j ∈ univ.erase i, (Function.update A i F j).card =
      ∑ j ∈ univ.erase i, (A j).card :=
    sum_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  unfold weight
  rw [← add_sum_erase _ _ (mem_univ i),eq,Function.update_self,
    ← add_sum_erase univ (fun j => (A j).card) (mem_univ i)]
  omega

theorem Best.dependent (h : Best G A) (m : Free A e) (i : Fin k) :
    ∃ C ⊆ insert e (A i), Chain.CycleEdges G.step C := by
  by_contra! a
  have n := h.2 _ (h.1.replace m (i := i) Subset.rfl (G.forest_no_cycle.mpr a))
  have w := weight_update A i (insert e (A i))
  rw [card_insert_of_notMem (m i)] at w
  omega

theorem Best.swap (h : Best G A) (m : Free A e) (b : f ∈ A i)
    (t : (G.onEdges (insert e ((A i).erase f))).Forest) :
    ∃ B, Move G A B ∧ Free B f := by
  let F := insert e ((A i).erase f)
  have l : F ⊆ insert e (A i) := insert_subset_insert e (erase_subset _ _)
  have z := h.1.replace m l t
  have n : e ∉ (A i).erase f := fun r => m i (mem_erase.mp r).2
  have c : F.card = (A i).card := by unfold F;rw [card_insert_of_notMem n,card_erase_add_one b]
  have w := weight_update A i F
  rw [c] at w
  refine ⟨_,⟨⟨z,fun B v => (h.2 _ v).trans (by omega)⟩,e,m,fun j => ?_⟩,fun j => ?_⟩
  · by_cases a : j = i
    · subst j;rwa [Function.update_self]
    rw [Function.update_of_ne a]
    exact subset_insert _ _
  by_cases a : j = i
  · have u : f ≠ e := fun d => m i (d ▸ b)
    subst j;rw [Function.update_self];simp [F,u]
  rw [Function.update_of_ne a]
  exact disjoint_left.mp (h.1.2 _ _ (Ne.symm a)) b

end ForestPack
end Xu.UGraph
