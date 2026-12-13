import XuGraph.Chapter05.TourBound
import XuGraph.Chapter02.TreeDegrees
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Xu.Salesman

open Finset
variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W}
    {x y : V} {T : Finset E} {l r : List V} {M : List (V × V)}
    [Fintype V] [DecidableEq V]

theorem odd_nonempty (n : 2 ≤ Fintype.card V) (h : G.SpanningTree T) :
    2 ≤ (oddSet G T).card := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
  have a : (G.onEdges T).degreeClass 1 ⊆ oddSet G T := by
    intro i m
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp m).2]; simp⟩
  exact (Nat.le.intro ((G.onEdges T).leaf_formula h).symm).trans (card_le_card a)

variable [AddCommMonoid W] [LinearOrder W]

def Christofides (G : UGraph V E) (w : E → W) (d : V → V → W) (x : V) (l : List V) :=
  ∃ T M, G.MinimumTree w T ∧ BestPairs d (oddSet G T) M ∧
    ∃ p : (augment G T M).Walk x x, p.Euler ∧ shortcut x p.interior = l

theorem christofides_exists [Fintype E] (c : G.Complete) (w : E → W) (d : V → V → W) :
    ∃ x l, Christofides G w d x l := by
  obtain ⟨T,h⟩ := minimum_exists c w
  obtain ⟨M,b⟩ := best_pairs_exists d (even_set G T)
  obtain ⟨x,p,e⟩ := augment_euler h.1 b.1
  exact ⟨x,_,T,M,h,b,p,e,rfl⟩

theorem Christofides.visits (h : Christofides G w d x l) : Visits x l := by
  obtain ⟨_,_,_,_,p,a,rfl⟩ := h
  exact shortcut_visits ((covers_iff p).mp a.2.2)

theorem Christofides.hamilton (h : Christofides G w d x l) (n : 3 ≤ Fintype.card V)
    (c : G.Complete) (k : Represents G w d) :
    ∃ p : G.Walk x x, p.HamiltonCycle ∧ p.interior = l ∧ p.pathWeight w = via d x l x := by
  obtain ⟨p,a,rfl⟩ := complete_cycle n c h.visits
  exact ⟨p,a,rfl,k.cost p a.1.1⟩

variable [IsOrderedCancelAddMonoid W]

omit [Fintype V] in
theorem shortcut_augment (m : Distances d) (k : Represents G w d)
    {p : (augment G T M).Walk x x} (e : p.Euler) :
    via d x (shortcut x p.interior) x ≤ T.sum w + pairCost d M := by
  have a : Represents (augment G T M) _ d :=
    merge_represents (on_represents k T) (pair_represents m.symm G.vertices M)
  exact (shortcut_cost m (fun e i j b => (a e i j b).ge) p e.2.2).2.trans_eq
    (augment_cost (G := G) (T := T) (M := M) e w d)

theorem Christofides.bound (h : Christofides G w d x l) (m : Distances d)
    (k : Represents G w d) (u : Visits y r) :
    ∃ T, G.MinimumTree w T ∧ via d x l x + via d x l x ≤ T.sum w + T.sum w + via d y r y := by
  obtain ⟨T,M,t,b,p,a,rfl⟩ := h
  have v := shortcut_augment (T := T) (M := M) m k a
  have z := add_le_add v v
  rw [add_add_add_comm] at z
  exact ⟨T,t,z.trans (add_le_add_right (half_tour m (even_set G T) u b) _)⟩

theorem Christofides.performance (h : Christofides G w d x l) (n : 3 ≤ Fintype.card V)
    (c : G.Complete) (m : Distances d) (k : Represents G w d) (u : Visits y r) :
    via d x l x + via d x l x ≤ via d y r y + via d y r y + via d y r y := by
  obtain ⟨_,t,b⟩ := h.bound m k u
  have a := mst_le_tour n c k t (weight_nonneg k m) u
  exact b.trans (add_le_add_left (add_le_add a a) _)

theorem Christofides.strict (h : Christofides G w d x l) (n : 3 ≤ Fintype.card V)
    (c : G.Complete) (m : Distances d) (k : Represents G w d) (u : Visits y r)
    (pos : 0 < via d y r y) :
    via d x l x + via d x l x < via d y r y + via d y r y + via d y r y := by
  obtain ⟨_,t,b⟩ := h.bound m k u
  have a := mst_lt_of_positive (by omega) c k t u pos
  exact b.trans_lt (add_lt_add_left (add_lt_add a a) _)

theorem Closure.approximate [Nonempty V] (h : Closure G w d) (pos : ∀ i, 0 ≤ w i)
    (n : 3 ≤ Fintype.card V) :
    ∃ x l, Christofides (full V) (h.distances pos).edgeWeight d x l ∧
      ∃ p : G.Walk x x, Route p ∧ p.pathWeight w = via d x l x ∧
        ∀ z (q : G.Walk z z), Route q → p.pathWeight w + p.pathWeight w ≤
          q.pathWeight w + q.pathWeight w + q.pathWeight w := by
  classical
  let m := h.distances pos
  obtain ⟨x,l,a⟩ := christofides_exists (full_complete V) m.edgeWeight d
  obtain ⟨p,b,k⟩ := h.to_route a.visits
  refine ⟨x,l,a,p,b,k,fun z q t => ?_⟩
  rw [k]
  obtain ⟨j,u⟩ := h.from_route pos q t
  exact (a.performance n (full_complete V) m m.represents j).trans
    (add_le_add (add_le_add u u) u)

section
variable {f : V → V → ℝ} {g : E → ℝ}

noncomputable def ratio (approximate optimal : ℝ) (_ : 0 < optimal) := approximate / optimal

def Approximation (α : ℝ) (d : V → V → ℝ) (A : V → List V → Prop) :=
  (∃ i l, A i l) ∧ ∀ i l, A i l → Visits i l ∧
    ∀ j r, BestTour d j r → via d i l i ≤ α * via d j r j

theorem Christofides.ratio_bound (h : Christofides G g f x l) (n : 3 ≤ Fintype.card V)
    (c : G.Complete) (m : Distances f) (k : Represents G g f) (u : BestTour f y r)
    (pos : 0 < via f y r y) :
    1 ≤ ratio (via f x l x) (via f y r y) pos ∧ ratio (via f x l x) (via f y r y) pos < 3/2 := by
  rw [ratio,le_div_iff₀ pos,one_mul,div_lt_iff₀ pos]
  exact ⟨u.2 _ _ h.visits,by linarith only [h.strict n c m k u.1 pos]⟩

theorem approximation [Fintype E] (n : 3 ≤ Fintype.card V) (c : G.Complete)
    (m : Distances f) (k : Represents G g f) :
    Approximation (3/2) f (Christofides G g f) := by
  refine ⟨christofides_exists c _ _,fun _ _ h => ⟨h.visits,fun _ _ u => ?_⟩⟩
  linarith only [h.performance n c m k u.1]

end
end Xu.Salesman
