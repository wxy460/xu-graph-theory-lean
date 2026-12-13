import XuGraph.Chapter04.MaxFlow

namespace Xu.DGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (D : DGraph V E) {x y : V}

def withSpokes (x : V) : DGraph V (E ⊕ V) :=
  ⟨D.vertices,Sum.elim D.ends (fun v => (x,v))⟩

theorem spokes_connected (x : V) : (D.withSpokes x).Connected := by
  intro a b
  exact Relation.ReflTransGen.head (.inr (show (D.withSpokes x).Arc x a from ⟨.inr a,rfl⟩))
    (.single (.inl ⟨.inr b,rfl⟩))

def unitNetwork (d : x ≠ y) : CapacityNetwork V (E ⊕ V) :=
  ⟨⟨D.withSpokes x,D.spokes_connected x,x,y,d,Sum.elim (fun _ => 1) (fun _ => 0)⟩,
    by rintro (_|_) <;> simp⟩

theorem unit_integral (d : x ≠ y) : (D.unitNetwork d).Integral := by
  rintro (i|v)
  · exact ⟨1,(Nat.cast_one).symm⟩
  exact ⟨0,(Nat.cast_zero).symm⟩

variable [Fintype E] [DecidableEq V]

structure UnitFlow (x y : V) (k : ℕ) (f : E → ℝ) : Prop where
  binary : ∀ a, f a = 0 ∨ f a = 1
  start : D.divergence f x = k
  middle : ∀ v, v ≠ x → v ≠ y → D.divergence f v = 0

variable [Fintype V]

omit [DecidableEq V] in
theorem unit_capacity (d : x ≠ y) (C : (D.unitNetwork d).Cut) :
    (D.unitNetwork d).capacity C = D.outSize C.side := by
  rw [CapacityNetwork.capacity,Fintype.sum_sum_type,outSize,Nat.cast_sum]
  have z (v : V) : (D.unitNetwork d).weight (.inr v) = 0 := rfl
  simp only [z,ite_self,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro e _
  have eq : (D.unitNetwork d).graph.Leaves C.side (.inl e) ↔ D.Leaves C.side e := Iff.rfl
  simp only [eq,show (D.unitNetwork d).weight (.inl e) = 1 from rfl,apply_ite Nat.cast,
    Nat.cast_zero,Nat.cast_one]

theorem unit_net (d : x ≠ y) {f : E ⊕ V → ℝ} (h : (D.unitNetwork d).Flow f) (v : V) :
    D.divergence (f ∘ Sum.inl) v = (D.unitNetwork d).net f v := by
  have z (a : V) : f (.inr a) = 0 :=
    (h.1 (.inr a)).2.antisymm (h.1 (.inr a)).1
  rw [CapacityNetwork.net,Fintype.sum_sum_type]
  simp only [z,ite_self,sub_self,sum_const_zero,add_zero]
  rfl

def LeastOut (x y : V) (S : Set V) :=
  x ∈ S ∧ y ∉ S ∧ ∀ T : Set V, x ∈ T → y ∉ T → D.outSize S ≤ D.outSize T

theorem unit_solution (d : x ≠ y) :
    ∃ S f, D.LeastOut x y S ∧ D.UnitFlow x y (D.outSize S) f := by
  obtain ⟨f,C,h,_,m,t⟩ := (D.unitNetwork d).integral_max_flow (D.unit_integral d)
  refine ⟨C.side,f ∘ Sum.inl,⟨C.start,C.stop,?_⟩,⟨?_,?_,?_⟩⟩
  · intro T u w
    let B : (D.unitNetwork d).Cut := ⟨T,u,w⟩
    exact Nat.cast_le.mp (by rw [← D.unit_capacity d C,← D.unit_capacity d B];exact m B :
      (D.outSize C.side : ℝ) ≤ D.outSize B.side)
  · intro a
    obtain ⟨i,u⟩ := h.2 (.inl a)
    have e : f (.inl a) ≤ 1 := (h.1.1 (.inl a)).2
    rw [u] at e
    have z : i ≤ 1 := by exact_mod_cast e
    interval_cases i <;> simp [u]
  · rw [D.unit_net d h.1,← D.unit_capacity d C,← t]
    rfl
  intro v a b
  rw [D.unit_net d h.1]
  exact h.1.2 _ a b

end
end Xu.DGraph
