import XuGraph.Chapter02.SpanningForests

namespace Xu.UGraph
open Finset
open scoped symmDiff
variable {V E : Type*} (G : UGraph V E) {F C H : Finset E} {x y : V} {e : E}

theorem restrict_edges (p : G.Walk x y) (sub : ∀ a ∈ p.edges, a ∈ F) :
    ∃ q : (G.onEdges F).Walk x y, q.vertices = p.vertices ∧ q.edges.map Subtype.val = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons a h q ih =>
    obtain ⟨r,v,w⟩ := ih fun _ m => sub _ (List.mem_cons_of_mem _ m)
    exact ⟨.cons ⟨a,sub a List.mem_cons_self⟩ h r,congrArg (List.cons _) v,
      congrArg (List.cons _) w⟩

theorem forest_no_cycle :
    (G.onEdges F).Forest ↔ ∀ C ⊆ F, ¬ Chain.CycleEdges G.step C := by
  classical
  constructor
  · rintro tree C sub ⟨v,p,h,m⟩
    obtain ⟨q,a,b⟩ := G.restrict_edges p fun e t => sub ((m e).mpr t)
    apply tree
    refine ⟨_,_,q,⟨?_,?_,?_⟩,rfl⟩
    · have pos := h.1
      rwa [Chain.length,← b,List.length_map] at pos
    · rw [a]
      exact h.2.1
    apply List.Nodup.of_map Subtype.val
    rw [b]
    exact h.2.2
  rintro no ⟨_,v,p,h,rfl⟩
  obtain ⟨q,a,b⟩ := G.restore_edges p
  apply no q.edges.toFinset
  · intro e m
    rw [List.mem_toFinset,b,List.mem_map] at m
    obtain ⟨i,_,rfl⟩ := m
    exact i.property
  refine ⟨_,q,⟨?_,?_,?_⟩,fun _ => List.mem_toFinset⟩
  · rw [Chain.length,b,List.length_map]
    exact h.1
  · rw [a]
    exact h.2.1
  rw [Chain.Trail,b]
  exact List.Nodup.map Subtype.val_injective h.2.2

theorem cycle_insertion [DecidableEq E] (h : (G.onEdges F).Forest)
    (c : Chain.CycleEdges G.step C) (sub : C ⊆ insert e F) : e ∈ C := by
  by_contra no
  exact G.forest_no_cycle.mp h C (fun a m => (mem_insert.mp (sub m)).resolve_left
    (fun eq => no (eq ▸ m))) c

theorem unique_even_on [DecidableEq E] [DecidableEq V] (h : (G.onEdges F).Forest)
    (c : G.EvenOn C) (d : G.EvenOn H) (agree : ∀ e ∉ F, e ∈ C ↔ e ∈ H) : C = H := by
  have sub : C ∆ H ⊆ F := by
    intro e m
    by_contra out
    rw [mem_symmDiff,agree _ out] at m
    tauto
  ext e
  by_contra ne
  have m : e ∈ C ∆ H := by rw [mem_symmDiff];tauto
  obtain ⟨B,b,_,cycle⟩ := G.cycle_in_even (G.evenOn_closed c d) m
  exact G.forest_no_cycle.mp h B (b.trans sub) cycle

theorem fundamental_cycle [Finite V] [DecidableEq E] (h : G.SpanningForest F) (out : e ∉ F) :
    ∃! C, Chain.CycleEdges G.step C ∧ C ⊆ insert e F := by
  classical
  have n : ¬ (G.onEdges (insert e F)).Forest := by
    intro hf
    obtain ⟨S,m⟩ := G.forest_on_iff.mp hf e (mem_insert_self _ _)
    obtain ⟨a,ha,c⟩ := G.same_components.mp h.2 S ⟨e,(m e (mem_insert_self _ _)).mpr rfl⟩
    exact out (((m a (mem_insert_of_mem ha)).mp c) ▸ ha)
  rw [forest_no_cycle] at n
  push Not at n
  obtain ⟨C,sub,c⟩ := n
  refine ⟨C,⟨c,sub⟩,?_⟩
  rintro H ⟨d,b⟩
  apply G.unique_even_on h.1 (G.cycle_degree d).1 (G.cycle_degree c).1
  intro a m
  constructor
  · intro x
    rw [(mem_insert.mp (b x)).resolve_right m]
    exact G.cycle_insertion h.1 c sub
  intro x
  rw [(mem_insert.mp (sub x)).resolve_right m]
  exact G.cycle_insertion h.1 d b

variable [Fintype E]

def cograph [DecidableEq E] (F : Finset E) := G.onEdges Fᶜ

def Coforest (H : Finset E) : Prop := ∃ F, G.SpanningForest F ∧ ∀ e, e ∈ H ↔ e ∉ F

def Cotree (H : Finset E) : Prop := ∃ F, G.SpanningTree F ∧ ∀ e, e ∈ H ↔ e ∉ F

variable [Fintype V]

noncomputable def cycleRank := G.size + G.components - G.order

theorem cycle_rank_count (h : G.SpanningForest F) [DecidableEq E] :
    G.cycleRank = Fᶜ.card := by
  rw [cycleRank,size,card_compl]
  have eq := G.spanning_size h
  omega

theorem cycle_lower : G.cycleRank ≤ (Chain.cycleSets G.step).card := by
  classical
  obtain ⟨F,h⟩ := G.spanning_forest_exists
  choose C prop using fun e : ↥(Fᶜ : Finset E) =>
    (G.fundamental_cycle h (mem_compl.mp e.property)).exists
  have inj : Function.Injective C := by
    intro a b eq
    have m := G.cycle_insertion h.1 (prop a).1 (prop a).2
    rw [eq] at m
    exact Subtype.ext ((mem_insert.mp ((prop b).2 m)).resolve_right (mem_compl.mp a.property))
  rw [G.cycle_rank_count h,← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun e => (⟨C e,Chain.cycle_sets_mem.mpr (prop e).1⟩ : ↥(Chain.cycleSets G.step)))
    (fun _ _ p => inj (congrArg Subtype.val p)) |>.trans (Fintype.card_coe _).le

end Xu.UGraph
