import XuGraph.Chapter06.Vizing
import XuGraph.Chapter06.EdgeRegular

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

namespace Figure611

def graph (m : ℕ) : UGraph (Fin 3) (Fin 3 × Fin m) :=
  ⟨inferInstance,fun e => s(e.1,e.1 + 1)⟩

def color (e : Fin 3 × Fin m) : Fin (3*m) :=
  ⟨e.1.val*m+e.2.val,by
    have h := Nat.mul_le_mul_right m e.1.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem distinct : Function.Injective (@color m) := by
  have h {a b : Fin 3 × Fin m} (t : color a = color b) : a.1 ≤ b.1 := by
    have u := congrArg Fin.val t
    change a.1.val * m + a.2.val = b.1.val*m + b.2.val at u
    by_contra! d
    have j := Nat.mul_le_mul_right m (show b.1.val+1 ≤ a.1.val from d)
    rw [Nat.succ_mul] at j
    omega
  intro a b u
  have r := (h u).antisymm (h u.symm)
  have t := congrArg Fin.val u
  simp only [color,r,add_right_inj] at t
  exact Prod.ext r (Fin.ext t)

theorem colored (m : ℕ) : (graph m).EdgeColoring (3*m) color :=
  fun _ _ t => distinct.ne t.1

theorem loopless (m : ℕ) : (graph m).Loopless :=
  fun e => (show ∀ i : Fin 3, i ≠ i+1 by decide) e.1

theorem regular (m : ℕ) : (graph m).Regular (2*m) := by
  intro x
  rw [degree,Fintype.sum_prod_type]
  fin_cases x <;> simp [graph,multiplicity,Fin.sum_univ_succ] <;> omega

theorem mu (m : ℕ) : (graph m).maxMultiplicity = m := by
  apply le_antisymm
  · unfold maxMultiplicity
    apply Finset.sup_le
    rintro ⟨x,y⟩ _
    have j : Function.Injective (fun i : Fin 3 => s(i,i+1)) := by
      unfold Function.Injective
      decide
    rw [← Fintype.card_coe]
    refine (Fintype.card_le_of_injective (fun e => (e.val : Fin 3 × Fin m).2) ?_).trans
      (Fintype.card_fin _).le
    intro a b t
    exact Subtype.ext (Prod.ext
      (j ((mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm)) t)
  let f : Fin m → (graph m).bundle 0 1 :=
    fun j => ⟨(0,j),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have p : Function.Injective f := fun _ _ h => congrArg (fun a => a.val.2) h
  have t := Fintype.card_le_of_injective _ p
  rw [Fintype.card_coe,Fintype.card_fin] at t
  exact t.trans ((graph m).bundle_le_max _ _)

theorem index (m : ℕ) : (graph m).chiEdge = 3*m := by
  refine le_antisymm (chiEdge_le.mpr ⟨_,colored m⟩) ?_
  obtain ⟨c,p⟩ := (graph m).chiEdge_spec.1
  simpa [size,order] using EdgeColoring.volume p (loopless m)

theorem sharp (m : ℕ) :
    (graph m).chiEdge = (graph m).maxDegree + (graph m).maxMultiplicity ∧
    2*(graph m).chiEdge = 3*(graph m).maxDegree := by
  rw [index,mu,(graph m).regular_max (regular m)]
  omega

theorem misprint (a : 0 < m) : (graph m).chiEdge ≠ 2*(graph m).maxMultiplicity := by
  rw [index,mu]
  omega

end Figure611

end Xu.UGraph
