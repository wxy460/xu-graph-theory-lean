import XuGraph.Chapter06.DoubleTriangle
import XuGraph.Chapter06.NearSeven

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Six

def share (m d : ℕ) : ℕ :=
  if d = 2 then 7 else if d = 3 then (if m = 1 then 5 else 3)
  else if d = 4 then 2 else 0

noncomputable def send (G : UGraph V E) (x y : V) :=
  if G.degree x = 6 then
    if (G.lightNear 6 x).card = 0 then 1 else share (G.lightNear 6 x).card (G.degree y)
  else 0

noncomputable def spend (G : UGraph V E) (x : V) := ∑ y ∈ G.near x, send G x y
noncomputable def receive (G : UGraph V E) (x : V) := ∑ y ∈ G.near x, send G y x

def Balanced (G : UGraph V E) (x : V) : Prop :=
  24 + spend G x ≤ 5 * G.degree x + receive G x

theorem short (h : G.EdgeTight 6) (a : G.Adj x y) :
    (G.lightNear 6 x).card < G.degree y := by
  have s : G.lightNear 6 x ⊆ G.lowNear 6 x := by
    intro v m
    obtain ⟨b,d⟩ := mem_lightNear.mp m
    exact mem_lowNear.mpr ⟨b,by omega⟩
  exact lt_of_le_of_lt (card_le_card s) (by have := h.low_count a;omega)

theorem pays (d : G.degree x = 6) (m : 0 < (G.lightNear 6 x).card) :
    spend G x = ∑ y ∈ G.lightNear 6 x, share (G.lightNear 6 x).card (G.degree y) := by
  have s : G.lightNear 6 x ⊆ G.near x := filter_subset _ _
  unfold spend
  simp only [send,d,if_true,if_neg m.ne']
  symm
  apply sum_subset s
  intro y b v
  have t : ¬G.degree y + 2 ≤ 6 := fun l => v (mem_lightNear.mpr ⟨mem_near.mp b,l⟩)
  unfold share
  split_ifs <;> omega

theorem low (d : G.degree x < 6) : spend G x = 0 :=
  sum_eq_zero fun _ _ => by rw [send,if_neg d.ne]

theorem paid (a : G.Adj x y) (d : G.degree x ≤ 4) (dy : G.degree y = 6) :
    send G y x = share (G.lightNear 6 y).card (G.degree x) := by
  have t : 0 < (G.lightNear 6 y).card :=
    card_pos.mpr ⟨x,mem_lightNear.mpr ⟨G.adj_symm a,by omega⟩⟩
  simp [send,dy,t.ne']

theorem budget (t : U ⊆ G.near x) (q : ∀ y ∈ U, n ≤ send G y x) :
    U.card * n ≤ receive G x := by
  calc
    _ = ∑ _ ∈ U, n := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ y ∈ U, send G y x := sum_le_sum q
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg t fun _ _ _ => Nat.zero_le _

theorem near_tight (h : G.EdgeTight 6) (a : G.Adj x y) (b : G.Adj x v)
    (z : G.degree x + G.degree y ≤ 8) (n : v ≠ y) :
    G.degree v = 6 ∧ G.lightNear 6 v ⊆ {x,y} := by
  refine ⟨h.tight_neighbor a b z n,?_⟩
  intro t m
  obtain ⟨p,d⟩ := mem_lightNear.mp m
  simp only [mem_insert,mem_singleton]
  by_contra! e
  have := (h.tight_path a b p z n e.1 e.2).1
  omega

end Six

end Xu.UGraph
