import XuGraph.Chapter03.Octahedron
import XuGraph.Chapter03.OuterPancyclic
import XuGraph.Chapter02.TreeCounts

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E} {T : Finset E} {B : E → Finset E}
variable [DecidableEq E]

def FundamentalSystem (G : UGraph V E) (T : Finset E) (B : E → Finset E) :=
  G.SpanningForest T ∧ ∀ i ∉ T, Chain.CycleEdges G.step (B i) ∧ B i ⊆ insert i T

theorem FundamentalSystem.trace (h : G.FundamentalSystem T B) {e i : E}
    (m : e ∉ T) (l : i ∉ T) : e ∈ B i ↔ e = i := by
  obtain ⟨c,s⟩ := h.2 i l
  exact ⟨fun k => (mem_insert.mp (s k)).resolve_right m,
    by rintro rfl;exact G.cycle_insertion h.1.1 c s⟩

theorem fundamental_test [Finite V] [DecidableEq V] (t : G.SpanningForest T)
    (p : ∀ a ∉ T, ∀ v, G.degreeOn (B a) v % 2 = 0)
    (r : ∀ a ∉ T, ∀ j ∉ T, j ∈ B a ↔ j = a) : G.FundamentalSystem T B := by
  refine ⟨t,fun i m => ?_⟩
  obtain ⟨C,⟨c,b⟩,_⟩ := G.fundamental_cycle t m
  have eq : B i = C := by
    apply G.unique_even_on t.1 (fun v => Nat.even_iff.mpr (p i m v)) (G.cycle_degree c).1
    intro j l
    rw [r i m j l]
    exact ⟨by rintro rfl;exact G.cycle_insertion t.1 c b,
      fun a => (mem_insert.mp (b a)).resolve_right l⟩
  exact eq.symm ▸ And.intro c b

variable [Fintype E]

def systemCount (T : Finset E) (B : E → Finset E) (e : E) :=
  (Tᶜ.filter (fun i => e ∈ B i)).card

def EveryFundamentalThin (G : UGraph V E) :=
  ∀ T B, G.FundamentalSystem T B → ∀ e, systemCount T B e ≤ 2

def FundamentalDoubleCover (G : UGraph V E) :=
  ∃ T B C, G.FundamentalSystem T B ∧ Chain.CycleEdges G.step C ∧
    ∀ e, systemCount T B e + (if e ∈ C then 1 else 0) = 2

theorem FundamentalSystem.off_tree (h : G.FundamentalSystem T B) {e : E} (m : e ∉ T) :
    systemCount T B e = 1 := by
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext i
  rw [mem_filter,mem_compl,mem_singleton]
  exact ⟨fun j => ((h.trace m j.1).mp j.2).symm,by rintro rfl;exact ⟨m,(h.trace m m).mpr rfl⟩⟩

theorem system_total (T : Finset E) (B : E → Finset E) :
    ∑ e, systemCount T B e = ∑ i ∈ Tᶜ, (B i).card := by
  simp only [systemCount,card_filter]
  rw [sum_comm]
  simp

theorem fundamental_system_exists [Finite V] (G : UGraph V E) :
    ∃ T B, G.FundamentalSystem T B := by
  classical
  obtain ⟨T,t⟩ := G.spanning_forest_exists
  let B := fun i => if m : i ∉ T then (G.fundamental_cycle t m).exists.choose else ∅
  refine ⟨T,B,t,fun i m => ?_⟩
  dsimp only [B]
  rw [dif_pos m]
  exact (G.fundamental_cycle t m).exists.choose_spec

omit [Fintype E] in
theorem simple_cycle_length (s : G.Simple) {C : Finset E} (b : Chain.CycleEdges G.step C) :
    3 ≤ C.card := by
  obtain ⟨x,p,c,m⟩ := b
  have d : C = p.edges.toFinset := by ext i;rw [List.mem_toFinset,m]
  rw [d,List.toFinset_card_of_nodup c.2.2]
  exact G.simple_cycle_lower s p c

theorem FundamentalSystem.thin_bound (h : G.FundamentalSystem T B) (s : G.Simple)
    (a : ∀ e, systemCount T B e ≤ 2) : Tᶜ.card ≤ T.card := by
  have b : ∑ _ ∈ Tᶜ, (3 : ℕ) ≤ ∑ i ∈ Tᶜ, (B i).card :=
    sum_le_sum (fun i m => simple_cycle_length s (h.2 i (mem_compl.mp m)).1)
  rw [sum_const,smul_eq_mul,← system_total,← sum_add_sum_compl T] at b
  have u : ∑ e ∈ T, systemCount T B e ≤ ∑ _ ∈ T, (2 : ℕ) := sum_le_sum fun e _ => a e
  have v : ∑ e ∈ Tᶜ, systemCount T B e = ∑ _ ∈ Tᶜ, (1 : ℕ) :=
    sum_congr rfl fun _ m => h.off_tree (mem_compl.mp m)
  rw [sum_const,smul_eq_mul] at u v
  omega

theorem MaximalPlanar.no_thin [Fintype V] (p : G.MaximalPlanar) (n : 5 ≤ G.order)
    (h : G.FundamentalSystem T B) : ∃ e, 3 ≤ systemCount T B e := by
  by_contra! k
  have b := h.thin_bound p.1 (fun e => Nat.le_of_lt_succ (k e))
  have j := G.spanning_size h.1
  obtain ⟨R⟩ := p.2.1
  rw [G.connected_iff_one.mp (R.maximal_connected p)] at j
  have u := p.edges (by omega)
  have v : T.card + Tᶜ.card = G.size := card_add_card_compl _
  omega

theorem MaximalPlanar.not_every_thin [Fintype V] (p : G.MaximalPlanar)
    (n : 5 ≤ G.order) : ¬G.EveryFundamentalThin := by
  intro h
  obtain ⟨T,B,t⟩ := G.fundamental_system_exists
  obtain ⟨e,m⟩ := p.no_thin n t
  exact (h T B t e).not_gt m

theorem MaximalPlanar.no_fundamental_cover [Fintype V] (p : G.MaximalPlanar)
    (n : 5 ≤ G.order) : ¬G.FundamentalDoubleCover := by
  rintro ⟨T,B,C,h,_,t⟩
  obtain ⟨e,m⟩ := p.no_thin n h
  have e' := t e
  omega

theorem octahedron_no_cover :
    (Grid.graph Grid.octahedronE).MaximalPlanar ∧
      ¬(Grid.graph Grid.octahedronE).FundamentalDoubleCover :=
  ⟨Grid.octahedron_maximal,Grid.octahedron_maximal.no_fundamental_cover (by decide)⟩

end Xu.UGraph
