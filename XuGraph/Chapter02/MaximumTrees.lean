import XuGraph.Chapter02.Prim
import XuGraph.Chapter02.Kruskal

namespace Xu
open Finset
variable {V E W : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]

namespace UGraph
variable (G : UGraph V E) (w : E → W) (es : List E) (r : V)

omit [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E] [IsOrderedCancelAddMonoid W] in
theorem maximum_dual (T : Finset E) :
    G.MaximumTree w T ↔ G.MinimumTree (fun e => OrderDual.toDual (w e)) T := by
  have eq (F : Finset E) :
      F.sum (fun e => OrderDual.toDual (w e)) = OrderDual.toDual (F.sum w) := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F h ih =>
      rw [sum_insert h,sum_insert h,ih]
      rfl
  unfold MaximumTree MinimumTree
  simp only [eq,OrderDual.toDual_le_toDual]

noncomputable def prim := (G.orient (fun _ => false)).prim w es r
noncomputable def kruskal := (G.orient (fun _ => false)).kruskal w es

theorem prim_correct (all : ∀ e, e ∈ es) (c : G.Connected) :
    G.MinimumTree w (G.prim w es r) := by
  let D := G.orient (fun _ => false)
  have o : D.underlying = G := G.orient_valid _
  have h := D.prim_correct w es r all (D.connected_underlying.mpr (o.symm ▸ c))
  rw [o] at h
  exact h

theorem kruskal_correct (all : ∀ e, e ∈ es) (c : G.Connected) :
    G.MinimumTree w (G.kruskal w es) := by
  let D := G.orient (fun _ => false)
  have o : D.underlying = G := G.orient_valid _
  have h := D.kruskal_correct w es all (D.connected_underlying.mpr (o.symm ▸ c))
  rw [o] at h
  exact h

omit [DecidableEq E] [DecidableEq V] in
theorem distinct_unique (c : G.Connected) (i : Function.Injective w) :
    ∃! T, G.MinimumTree w T := by
  classical
  let D := G.orient (fun _ => false)
  have o : D.underlying = G := G.orient_valid _
  have l : ∀ e : E, e ∈ (univ : Finset E).toList := by simp
  exact o ▸ D.prim_unique w _ l (D.connected_underlying.mpr (o.symm ▸ c)) i

theorem prim_maximum (all : ∀ e, e ∈ es) (c : G.Connected) :
    G.MaximumTree w (G.prim (fun e => OrderDual.toDual (w e)) es r) :=
  (G.maximum_dual w _).mpr (G.prim_correct _ es r all c)

theorem kruskal_maximum (all : ∀ e, e ∈ es) (c : G.Connected) :
    G.MaximumTree w (G.kruskal (fun e => OrderDual.toDual (w e)) es) :=
  (G.maximum_dual w _).mpr (G.kruskal_correct _ es all c)

end UGraph
end Xu
