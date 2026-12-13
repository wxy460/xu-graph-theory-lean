import XuGraph.Chapter04.ResidualLevels

namespace Xu.CapacityNetwork
open Finset
open scoped Classical
variable {V E : Type*} (N : CapacityNetwork V E) {f : E → ℝ} {p : N.Route}
  {e : E} {j : ℕ} {a : E × Bool}

def PossibleBottleneck (f : E → ℝ) (e : E) (j : ℕ) :=
  ∀ d, N.Levels f d → d N.sink ≤ 2*j+2 ∧
    (2*j+1 ≤ d N.sink → ∀ a : E × Bool, a.1 = e →
      d (N.graph.paired.tail a) < d (N.graph.paired.head a) → 0 < N.residual f a)

theorem either_sign {a b : E × Bool} (t : a.1 = b.1) : a = b ∨ opposite a = b := by
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp_all [opposite]

theorem current_pair (s : N.Shortest f p) (m : a ∈ p.edges)
    (low : 2*j+1 ≤ p.length) (high : p.length ≤ 2*j+2) :
    N.PossibleBottleneck f a.1 j := by
  intro d l
  refine ⟨(N.levels_lower l (N.shortest_path s)).trans high,fun t b u w => ?_⟩
  rcases either_sign u with rfl|rfl
  · exact s.1.2 _ m
  exact ((N.levels_opposite s.1 l (by omega) m).not_gt w).elim

variable [Fintype V] [Fintype E]

theorem later_pair (s : N.Shortest f p) (q : N.PossibleBottleneck (N.augment f p) e j) :
    N.PossibleBottleneck f e j := by
  obtain ⟨d,l,t⟩ := N.shortest_potential s
  have h := (q d (N.levels_remain s.1 l (by omega))).1
  intro g r
  have c := N.levels_lower r (N.shortest_path s)
  refine ⟨by omega,fun b a i w => ?_⟩
  have n : p.length ≤ g N.sink + 1 := by omega
  have v := (q g (N.levels_remain s.1 r n)).2 b a i w
  exact (N.new_residual s.1 v).resolve_right (fun m => (N.levels_opposite s.1 r n m).not_gt w)

theorem spent_pair (s : N.Shortest f p) (m : a ∈ p.edges)
    (t : N.residual f a = N.bottleneck f p) (low : 2*j+1 ≤ p.length) :
    ¬ N.PossibleBottleneck (N.augment f p) a.1 j := by
  obtain ⟨d,l,r⟩ := N.shortest_potential s
  intro q
  have b := (q d (N.levels_remain s.1 l (by omega))).2 (by omega) a rfl
  have c := N.levels_step s.1 l (k := 0) (by omega) m
  have w := b (by omega)
  rw [N.bottleneck_saturated s.1 m t] at w
  exact lt_irrefl _ w

noncomputable def remainingPairs (f : E → ℝ) :=
  (univ ×ˢ range (Fintype.card V / 2)).filter (fun a : E × ℕ => N.PossibleBottleneck f a.1 a.2)

theorem remaining_bound (f : E → ℝ) :
    (N.remainingPairs f).card ≤ Fintype.card E * (Fintype.card V / 2) := by
  unfold remainingPairs
  apply le_trans (card_filter_le _ _)
  rw [card_product,card_univ,card_range]

theorem remaining_decreases (s : N.Shortest f p) :
    (N.remainingPairs (N.augment f p)).card < (N.remainingPairs f).card := by
  apply card_lt_card
  constructor
  · intro b i
    obtain ⟨l,q⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨l,N.later_pair s q⟩
  obtain ⟨a,m,t⟩ := N.bottleneck_attained f p
  have r := List.Nodup.length_le_card s.1.1
  rw [p.length_vertices] at r
  have w := List.length_pos_of_mem m
  change 0 < p.length at w
  let j := (p.length-1)/2
  have b : 2*j+1 ≤ p.length := by unfold j;omega
  have i : (a.1,j) ∈ N.remainingPairs f :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp [j];omega)⟩,
      N.current_pair s m b (by unfold j;omega)⟩
  exact fun sub => N.spent_pair s m t b (mem_filter.mp (sub i)).2

end Xu.CapacityNetwork
