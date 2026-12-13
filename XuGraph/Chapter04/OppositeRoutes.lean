import XuGraph.Chapter04.RegularPartner
import XuGraph.Chapter04.EulerMenger

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) {x y : V} {k : ℕ}

def BothWays (x y : V) (k : ℕ) :=
  ∃ (L : List (D.DirectedWalk x y)) (P : List (D.DirectedWalk y x)),
    L.length = k ∧ P.length = k ∧ (L.flatMap Chain.edges ++ P.flatMap Chain.edges).Nodup ∧
    (∀ p ∈ L, p.Path) ∧ ∀ p ∈ P, p.Path

theorem BothWays.mono {D : DGraph V E} (h : D.BothWays x y k) {j : ℕ} (le : j ≤ k) :
    D.BothWays x y j := by
  obtain ⟨L,P,r,u,t,a,b⟩ := h
  refine ⟨L.take j,P.take j,by simp [r,le],by simp [u,le],?_,
    fun _ m => a _ (List.mem_of_mem_take m),fun _ m => b _ (List.mem_of_mem_take m)⟩
  exact ((List.take_sublist j L).flatMap _ |>.append ((List.take_sublist j P).flatMap _)).nodup t

variable [Fintype E] [DecidableEq V]

theorem divergence_one (v : V) :
    D.divergence (fun _ => 1) v = (D.outDegree v : ℝ) - D.inDegree v := by
  simp only [divergence,outDegree,inDegree,sum_sub_distrib,Nat.cast_sum,apply_ite Nat.cast,
    Nat.cast_zero,Nat.cast_one]

theorem divergence_sub (f g : E → ℝ) (v : V) :
    D.divergence (fun i => f i - g i) v = D.divergence f v - D.divergence g v := by
  unfold divergence
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

variable [Fintype V]

theorem UnitFlow.stop {D : DGraph V E} {f : E → ℝ} (h : D.UnitFlow x y k f) (d : x ≠ y) :
    D.divergence f y = -(k : ℝ) := by
  have eq := h.cut (S := {y}ᶜ) d (fun b => b rfl)
  rw [D.divergence_at]
  have u : D.outWeight f {y}ᶜ = D.inWeight f {y} := by
    apply sum_congr rfl
    intro e _
    by_cases i : D.tail e = y <;> by_cases j : D.head e = y <;> simp [Leaves,Enters,i,j]
  have t : D.inWeight f {y}ᶜ = D.outWeight f {y} := by
    apply sum_congr rfl
    intro e _
    by_cases i : D.tail e = y <;> by_cases j : D.head e = y <;> simp [Leaves,Enters,i,j]
  rw [u,t] at eq
  rw [eq,neg_sub]

theorem UnitFlow.complement {D : DGraph V E} {f : E → ℝ} (h : D.UnitFlow x y k f)
    (d : x ≠ y) (b : D.Balanced) : D.UnitFlow y x k (fun e => 1 - f e) := by
  have z (v : V) : D.divergence (fun _ => 1) v = 0 := by rw [D.divergence_one,b v,sub_self]
  refine ⟨fun e => ?_,?_,fun v i j => ?_⟩
  · rcases h.binary e with t|t <;> simp [t]
  · rw [D.divergence_sub (fun _ => 1) f,z,h.stop d,zero_sub,neg_neg]
  rw [D.divergence_sub (fun _ => 1) f,z,h.middle v j i,sub_zero]

theorem balanced_routes (b : D.Balanced) (d : x ≠ y) : D.BothWays x y (Chain.eta D.step x y) := by
  obtain ⟨S,f,m,h⟩ := D.unit_solution d
  rw [D.edge_menger d,D.min_out_eq m]
  obtain ⟨L,i,j,s,a⟩ := h.paths d
  obtain ⟨P,u,t,w,c⟩ := (h.complement d b).paths d.symm
  refine ⟨L,P,i,u,List.nodup_append.mpr ⟨j,t,?_⟩,
    fun p e => p.simple_path D.compatible (s p e),fun p e => p.simple_path D.compatible (w p e)⟩
  rintro e g _ r rfl
  have l := c e r
  simp [a e g] at l

theorem source_surplus (d : x ≠ y)
    (a : ∀ v, v ≠ x → v ≠ y → D.BalancedAt v) (e : D.outDegree x = D.inDegree x + k) :
    k ≤ Chain.eta D.step x y := by
  have h : D.UnitFlow x y k (fun _ => 1) := by
    refine ⟨fun _ => .inr rfl,?_,fun v i j => ?_⟩
    · rw [D.divergence_one,e,Nat.cast_add,add_sub_cancel_left]
    rw [D.divergence_one,a _ i j,sub_self]
  rw [D.edge_menger d]
  exact D.packing_le_local d (D.unit_paths d h)

omit [Fintype V] [DecidableEq V] in
theorem underlying_cut_size (S : Set V) :
    (D.underlying.cutFin S).card = D.outSize S + D.inSize S := by
  rw [D.underlying.cut_card,outSize,inSize,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h : D.underlying.ends e = s(D.tail e,D.head e) := rfl
  by_cases i : D.tail e ∈ S <;> by_cases j : D.head e ∈ S <;>
    simp [D.underlying.sides h,Leaves,Enters,i,j]

theorem directed_partner {p : V → Bool} (h : D.underlying.Bipartition p)
    (r : D.Regular k) (x : V) : ∃ y, p x ≠ p y ∧ D.BothWays x y k := by
  have reg : D.underlying.Regular (k+k) := by
    intro v
    rw [D.underlying_degree,degree,(r v).1,(r v).2]
  have b : D.Balanced := fun v => (r v).1.trans (r v).2.symm
  obtain ⟨y,m,t⟩ := D.underlying.regular_partner h reg x
  have d : x ≠ y := fun e => m (congrArg _ e)
  refine ⟨y,m,(D.balanced_routes b d).mono ((D.eta_iff d k).mpr ?_)⟩
  intro S i j
  have u := D.underlying.eta_cut i j
  rw [t,D.underlying_cut_size,← D.balanced_iff.mp b S ⟨x,i⟩] at u
  omega

end Xu.DGraph
