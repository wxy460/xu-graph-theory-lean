import XuGraph.Chapter02.MinimumTrees
import Mathlib.Data.List.MinMax

namespace Xu
open Finset
variable {V E W I : Type*} [DecidableEq E] [LinearOrder W]

namespace UGraph
variable (G : UGraph V E) (w : E → W) {T : Finset E}

inductive Greedy : Finset E → Prop
  | start : Greedy ∅
  | step {F : Finset E} {e : E} : Greedy F → G.SafeStep w F e → Greedy (insert e F)

variable [Fintype V] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]

theorem Greedy.extend [Fintype E] (c : G.Connected) (h : G.Greedy w T) :
    G.Extendible w T := by
  induction h with
  | start =>
    obtain ⟨F,f⟩ := (G.minimum_iff w).mpr c
    exact ⟨F,f,empty_subset _⟩
  | step _ s ih => exact G.extend_light w ih s

theorem Greedy.forced (distinct : Function.Injective w) (h : G.Greedy w T)
    {H : Finset E} (t : G.MinimumTree w H) : T ⊆ H := by
  induction h with
  | start => exact empty_subset _
  | step _ s ih =>
    obtain ⟨F,_,sub,eq⟩ := G.minimum_exchange w t ih s
    exact eq distinct ▸ sub

theorem Greedy.optimal [Fintype E] (c : G.Connected) (h : G.Greedy w T)
    (size : T.card + 1 = G.order) : G.MinimumTree w T :=
  G.extendible_full w (Greedy.extend G w c h) size

theorem Greedy.unique (distinct : Function.Injective w) (h : G.Greedy w T)
    (size : T.card + 1 = G.order) {H : Finset E} (t : G.MinimumTree w H) : T = H :=
  eq_of_subset_of_card_le (Greedy.forced G w distinct h t)
    (Nat.add_right_cancel ((G.spanning_tree_size t.1).trans size.symm)).le

end UGraph
namespace DGraph
variable (D : DGraph V E) (w : E → W) (es : List E) [DecidableEq I] (p : V → I)
  {a : E} {T : Finset E}

def lightEdge : Option E :=
  (es.filter (fun e => p (D.tail e) != p (D.head e))).argmin w

omit [DecidableEq E] in
theorem pick_spec (all : ∀ e, e ∈ es) (h : D.lightEdge w es p = some a) :
    p (D.tail a) ≠ p (D.head a) ∧
      ∀ e, p (D.tail e) ≠ p (D.head e) → w a ≤ w e := by
  have m := Option.mem_def.mpr h
  refine ⟨?_,fun e ne => List.le_of_mem_argmin ?_ m⟩
  · simpa using (List.mem_filter.mp (List.argmin_mem m)).2
  exact List.mem_filter.mpr ⟨all _,by simpa using ne⟩

omit [DecidableEq E] in
theorem pick_exists (all : ∀ e, e ∈ es) (c : D.Connected) {x y : V} (n : p x ≠ p y) :
    ∃ a, D.lightEdge w es p = some a := by
  cases h : D.lightEdge w es p with
  | some a => exact ⟨a,rfl⟩
  | none =>
    rw [lightEdge,List.argmin_eq_none] at h
    let S := {u | p u = p x}
    obtain ⟨e,v⟩ := D.underlying.connected_iff_cut.mp (D.connected_underlying.mp c)
      S ⟨x,rfl⟩ ⟨y,Ne.symm n⟩
    have t : p (D.tail e) ≠ p (D.head e) := by
      intro q
      exact (D.underlying.sides (e := e) rfl).mp v (show _ = p x ↔ _ = p x by rw [q])
    have mem : e ∈ es.filter (fun b => p (D.tail b) != p (D.head b)) :=
      List.mem_filter.mpr ⟨all _,by simpa using t⟩
    simp [h] at mem

omit [DecidableEq E] in
theorem pick_safe (all : ∀ e, e ∈ es) (fixed : ∀ b ∈ T, p (D.tail b) = p (D.head b))
    (h : D.lightEdge w es p = some a) : D.underlying.SafeStep w T a := by
  obtain ⟨m,r⟩ := D.pick_spec w es p all h
  let S := {x | p x = p (D.tail a)}
  have side (e) : e ∈ D.underlying.cut S ↔
      ¬(p (D.tail e) = p (D.tail a) ↔ p (D.head e) = p (D.tail a)) :=
    D.underlying.sides (e := e) rfl
  refine ⟨S,fun b t v => (side b).mp v (by rw [fixed _ t]),
    (side a).mpr (fun e => m (e.mp rfl).symm),fun e v => r _ ?_⟩
  intro eq
  exact (side e).mp v (by rw [eq])

omit [DecidableEq E] in
theorem pick_new (all : ∀ e, e ∈ es) (fixed : ∀ b ∈ T, p (D.tail b) = p (D.head b))
    (h : D.lightEdge w es p = some a) : a ∉ T :=
  fun t => (D.pick_spec w es p all h).1 (fixed _ t)

end DGraph
end Xu
