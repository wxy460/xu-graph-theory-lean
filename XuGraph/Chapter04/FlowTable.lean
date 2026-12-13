import XuGraph.Chapter04.MaxFlow
import XuGraph.Chapter01.Connectivity

namespace Xu
open Finset
variable {n m : ℕ}

theorem DGraph.connected_index {E : Type*} (D : DGraph (Fin (n+2)) E)
    (h : ∀ v, v ≠ 0 → ∃ u, u < v ∧ D.Adj u v) : D.Connected := by
  have r (v : Fin (n+2)) : Relation.ReflTransGen D.underlying.Adj 0 v := by
    induction v using WellFoundedLT.induction with
    | ind i ih =>
      by_cases k : i = 0
      · subst i;exact .refl
      obtain ⟨u,t,b⟩ := h i k
      exact (ih u t).tail ((D.underlying_adj _ _).mpr b)
  apply D.connected_underlying.mpr
  intro a b
  exact D.underlying.related.trans (D.underlying.related.symm (r a)) (r b)

structure FlowTable (n m : ℕ) where
  ends : Fin m → Fin (n+2) × Fin (n+2)
  limit : Fin m → ℕ
  connected : (DGraph.mk (V := Fin (n+2)) inferInstance ends).Connected

namespace FlowTable
abbrev sink (n : ℕ) := Fin.last (n+1)

variable (T : FlowTable n m)

def graph : DGraph (Fin (n+2)) (Fin m) := ⟨inferInstance,T.ends⟩

def network : CapacityNetwork (Fin (n+2)) (Fin m) :=
  ⟨⟨T.graph,T.connected,0,sink n,by simp [sink],fun e => T.limit e⟩,fun _ => Nat.cast_nonneg _⟩

def sent (f : Fin m → ℕ) (v : Fin (n+2)) :=
  ∑ i, if (T.ends i).1 = v then f i else 0

def received (f : Fin m → ℕ) (v : Fin (n+2)) :=
  ∑ i, if (T.ends i).2 = v then f i else 0

abbrev Valid (f : Fin m → ℕ) :=
  (∀ e, f e ≤ T.limit e) ∧
    ∀ v, v ≠ 0 → v ≠ sink n → T.sent f v = T.received f v

def lift (f : Fin m → ℕ) (e : Fin m) : ℝ := f e

theorem net_lift (f : Fin m → ℕ) (v) :
    T.network.net (lift f) v = ↑(T.sent f v) - (T.received f v : ℝ) := by
  simp [CapacityNetwork.net,sent,received,lift,network,graph,DGraph.tail,DGraph.head,
    sum_sub_distrib,apply_ite Nat.cast]

theorem valid {f : Fin m → ℕ} (h : T.Valid f) : T.network.IntegralFlow (lift f) := by
  refine ⟨⟨fun e => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (h.1 e)⟩,fun v t k => ?_⟩,
    fun _ => ⟨_,rfl⟩⟩
  rw [net_lift,h.2 v t k,sub_self]

theorem integral : T.network.Integral := fun _ => ⟨_,rfl⟩

def crossing (S : Finset (Fin (n+2))) : Finset (Fin m) :=
  univ.filter fun e => (T.ends e).1 ∈ S ∧ (T.ends e).2 ∉ S

def cost (S : Finset (Fin (n+2))) := ∑ i ∈ T.crossing S, T.limit i

abbrev IsSide (S : Finset (Fin (n+2))) := 0 ∈ S ∧ sink n ∉ S

def cut (S : Finset (Fin (n+2))) (h : IsSide S) : T.network.Cut := ⟨S,h.1,h.2⟩

theorem cut_cost (S : Finset (Fin (n+2))) (h : IsSide S) :
    T.network.capacity (T.cut S h) = T.cost S := by
  classical
  rw [CapacityNetwork.capacity,cost,crossing,sum_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  change (if _ then (T.limit e : ℝ) else 0) = _
  by_cases a : (T.ends e).1 ∈ S ∧ (T.ends e).2 ∉ S
  · exact (if_pos (show T.graph.Leaves S e from a)).trans (by rw [if_pos a])
  exact (if_neg (show ¬ T.graph.Leaves S e from a)).trans (by rw [if_neg a,Nat.cast_zero])

theorem solution {f : Fin m → ℕ} {S : Finset (Fin (n+2))} {k : ℕ} (h : T.Valid f)
    (c : IsSide S) (e : T.sent f 0 = k + T.received f 0) (u : T.cost S = k) :
    T.network.Maximum (lift f) ∧ T.network.Minimum (T.cut S c) ∧
      T.network.value (lift f) = k ∧ T.network.capacity (T.cut S c) = k := by
  have w : T.network.value (lift f) = k := by
    change T.network.net (lift f) 0 = _
    rw [net_lift,e,Nat.cast_add,add_sub_cancel_right]
  have t : T.network.capacity (T.cut S c) = k := by rw [cut_cost,u]
  have g := T.network.optimal_of_equal _ (T.valid h).1 _ (w.trans t.symm)
  exact ⟨g.1,g.2,w,t⟩

def sides (n : ℕ) := (univ : Finset (Fin (n+2))).powerset.filter IsSide

theorem mem_sides {S : Finset (Fin (n+2))} : S ∈ sides n ↔ IsSide S := by
  simp [sides]

theorem all_sides (C : T.network.Cut) : ∃ S ∈ sides n, (S : Set _) = C.side := by
  classical
  refine ⟨C.side.toFinset,mem_sides.mpr ⟨Set.mem_toFinset.mpr C.start,
    fun i => C.stop (Set.mem_toFinset.mp i)⟩,Set.coe_toFinset _⟩

end FlowTable
end Xu
