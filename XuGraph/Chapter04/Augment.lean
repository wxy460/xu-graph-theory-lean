import XuGraph.Chapter04.Residual
import XuGraph.Chapter04.Extrema

namespace Xu
open Finset
noncomputable section
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E) [DecidableEq V]

def contribution (s : ℝ) (v : V) (a : E) :=
  (if D.tail a = v then s else 0) - (if D.head a = v then s else 0)

theorem telescope_walk (p : D.DirectedWalk x y) (s : ℝ) (v : V) :
    (p.edges.map (D.contribution s v)).sum =
      (if x = v then s else 0) - (if y = v then s else 0) := by
  induction p with
  | nil => simp [Chain.edges]
  | cons e t p ih =>
    rw [Chain.edges,List.map_cons,List.sum_cons,ih,contribution,tail,head,t]
    dsimp
    abel

variable [DecidableEq E]
theorem telescope_set (p : D.DirectedWalk x y) (a : p.Trail) (s : ℝ) (v : V) :
    ∑ i ∈ p.edges.toFinset, D.contribution s v i =
      (if x = v then s else 0) - (if y = v then s else 0) := by
  rw [List.sum_toFinset _ a,telescope_walk]
end DGraph

namespace CapacityNetwork
variable [DecidableEq E]

def adjust (f : E → ℝ) (F : Finset (E × Bool)) (s : ℝ) (a : E) :=
  f a + (if (a,false) ∈ F then s else 0) - (if (a,true) ∈ F then s else 0)

variable (N : CapacityNetwork V E) {f : E → ℝ} {F : Finset (E × Bool)} {s : ℝ}

theorem bounded_adjust (h : N.Bounded f) (t : 0 ≤ s) (b : ∀ i ∈ F, s ≤ N.residual f i) :
    N.Bounded (adjust f F s) := by
  intro a
  have hf := h a
  have u : (a,false) ∈ F → s ≤ N.weight a - f a := b _
  have v : (a,true) ∈ F → s ≤ f a := b _
  unfold adjust
  split_ifs with i j j
  · simpa using hf
  · specialize u i
    constructor <;> linarith
  · specialize v j
    constructor <;> linarith
  simpa using hf

theorem adjust_int (h : ∀ a, ∃ l : ℕ, f a = l) {k : ℕ}
    (t : ∀ a, 0 ≤ adjust f F k a) (a : E) : ∃ l : ℕ, adjust f F k a = l := by
  obtain ⟨i,b⟩ := h a
  let u := if (a,false) ∈ F then k else 0
  let v := if (a,true) ∈ F then k else 0
  have eq : adjust f F k a = ((i + u : ℕ) : ℝ) - v := by
    simp [adjust,b,u,v,apply_ite Nat.cast]
  have le : v ≤ i + u := Nat.cast_le.mp (sub_nonneg.mp (eq ▸ t a : 0 ≤ ((i + u : ℕ) : ℝ) - v))
  exact ⟨_,eq.trans (Nat.cast_sub le).symm⟩

variable [Fintype E] [DecidableEq V]

theorem net_adjust (f : E → ℝ) (F : Finset (E × Bool)) (s : ℝ) (v : V) :
    N.net (adjust f F s) v = N.net f v + ∑ e ∈ F, N.graph.paired.contribution s v e := by
  rw [show (∑ e ∈ F, N.graph.paired.contribution s v e) =
      ∑ e, if e ∈ F then N.graph.paired.contribution s v e else 0 by
        rw [sum_ite_mem,univ_inter],Fintype.sum_prod_type,net,net,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  simp only [adjust,DGraph.contribution,DGraph.paired,DGraph.tail,DGraph.head,
    Bool.false_eq_true,if_false,if_true,Prod.fst_swap,Prod.snd_swap]
  split_ifs <;> abel

theorem net_walk (f : E → ℝ) (p : N.graph.paired.DirectedWalk x y)
    (a : p.Trail) (s : ℝ) (v : V) :
    N.net (adjust f p.edges.toFinset s) v = N.net f v +
      ((if x = v then s else 0) - (if y = v then s else 0)) := by
  rw [net_adjust,N.graph.paired.telescope_set p a]

theorem augmentation (h : N.Flow f) {p : N.graph.paired.DirectedWalk N.source N.sink}
    (a : p.Trail) (t : 0 ≤ s) (b : ∀ i ∈ p.edges, s ≤ N.residual f i) :
    N.Flow (adjust f p.edges.toFinset s) ∧
    N.value (adjust f p.edges.toFinset s) = N.value f + s := by
  refine ⟨⟨N.bounded_adjust h.1 t (fun i j => b _ (List.mem_toFinset.mp j)),?_⟩,?_⟩
  · intro v g k
    rw [N.net_walk f p a,h.2 v g k]
    simp [Ne.symm g,Ne.symm k]
  rw [value,N.net_walk f p a]
  simp [N.distinct.symm,value]

end CapacityNetwork
end
end Xu
