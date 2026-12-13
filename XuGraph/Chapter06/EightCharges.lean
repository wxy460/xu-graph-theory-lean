import XuGraph.Chapter06.EdgeTransfers

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable [Fintype V] [Fintype E] [DecidableEq V]

namespace Eight

def basic (b : ℕ) := if b = 2 then 12 else if b = 3 then 6 else if b = 4 then 2 else 0

def extra (b : ℕ) := if b = 4 then 2 else if b = 5 then 3 else if b = 6 then 2 else 0

def pay (k a b : ℕ) := basic b + if a = k then extra b else 0

def cost (a : ℕ) := if a < 6 then 0 else if a = 6 then 2 else if a = 7 then 6 else 12

theorem budget {a : ℕ} (d : 2 ≤ a) : 36 + cost a ≤ 6*a + (a*basic a + 2*extra a) := by
  by_cases t : a ≤ 7
  · interval_cases a <;> decide
  simp only [cost,basic,extra,if_neg (by omega : ¬a < 6),if_neg (by omega : a ≠ 2),
    if_neg (by omega : a ≠ 3),if_neg (by omega : a ≠ 4),if_neg (by omega : a ≠ 5),
    if_neg (by omega : a ≠ 6),if_neg (by omega : a ≠ 7)]
  omega

theorem pay_top (t : 8 ≤ k) (a : ℕ) : pay k a k = 0 := by
  unfold pay basic extra
  split_ifs <;> omega

theorem allocated {a b l : ℕ} (t : 8 ≤ k) (d : a ≤ k)
    (h : 0 < l) (cap : l+(k-a) < b) : l * pay k a b ≤ cost a := by
  have e : 2 ≤ b := by omega
  by_cases p : b ≤ 6
  · interval_cases b <;> norm_num [pay,basic,extra] <;> unfold cost <;> split_ifs <;> omega
  have i : basic b = 0 := by unfold basic;split_ifs <;> omega
  have j : extra b = 0 := by unfold extra;split_ifs <;> omega
  simp [pay,i,j]

noncomputable def send (G : UGraph V E) (k : ℕ) (x y : V) :=
  pay k (G.degree x) (G.degree y)

theorem spends (h : G.EdgeTight k) (t : 8 ≤ k) (x : V) :
    ∑ y ∈ G.near x, send G k x y ≤ cost (G.degree x) := by
  have r : ∑ y ∈ G.near x, send G k x y = ∑ y ∈ G.lowNear k x, send G k x y := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y i j
    have a : G.degree y = k := by
      by_contra z
      exact j (mem_lowNear.mpr ⟨mem_near.mp i,z⟩)
    rw [send,a,pay_top t]
  rw [r]
  rcases (G.lowNear k x).eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨z,m,u⟩ := exists_max_image _ (send G k x) e
  refine (sum_le_sum u).trans ?_
  rw [sum_const,smul_eq_mul]
  exact allocated t (h.bounded x) (card_pos.mpr e) (h.low_count (mem_lowNear.mp m).1)

theorem gets (h : G.EdgeTight k) (a : G.Adj x y) :
    G.degree x * basic (G.degree x) + 2 * extra (G.degree x) ≤
      ∑ y ∈ G.near x, send G k y x := by
  unfold send pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.simple.near_card,← sum_filter,sum_const,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.top_count a)) _

theorem balance (h : G.EdgeTight k) (d : 8 ≤ k) (x : V) (q : x ∈ G.busy) :
    6*6 + ∑ y ∈ G.near x, send G k x y ≤
      6 * G.degree x + ∑ y ∈ G.near x, send G k y x := by
  obtain ⟨y,a⟩ := mem_busy.mp q
  have t := h.sum_degrees a
  have b := h.bounded y
  exact (Nat.add_le_add_left (spends h d x) 36).trans
    ((budget (by omega : 2 ≤ G.degree x)).trans (Nat.add_le_add_left (gets h a) _))

theorem average (h : G.EdgeTight k) (d : 8 ≤ k) :
    3 * G.busy.card ≤ G.size :=
  transfer_bound 6 (by decide) (send G k) (balance h d)

end Eight

theorem Planar.eight (p : G.Planar) (s : G.Simple) (d : 8 ≤ G.maxDegree) : G.ClassOne := by
  apply s.classify.resolve_right
  intro a
  obtain ⟨S,_,t⟩ := a.tight
  have b := (p.onEdges S).busy_edges t.simple (by rw [t.attained]; omega)
  have r := Eight.average t d
  omega

end Xu.UGraph
