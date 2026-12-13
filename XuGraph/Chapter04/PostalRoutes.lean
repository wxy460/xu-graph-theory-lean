import XuGraph.Chapter04.EulerSearch
import XuGraph.Chapter02.WeightedPaths
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V}
namespace Chain

def Postal (p : Chain R x x) := (∀ e, e ∈ p.edges) ∧ ∀ v, v ∈ p.vertices

def OptimalPost (w : E → ℝ) (p : Chain R x x) :=
  p.Postal ∧ ∀ ⦃y : V⦄ (q : Chain R y y), q.Postal → p.pathWeight w ≤ q.pathWeight w

def Postman (R : E → V → V → Prop) (w : E → ℝ) :=
  ∃ x, ∃ p : Chain R x x, p.OptimalPost w

def HasPost (R : E → V → V → Prop) := ∃ x, ∃ p : Chain R x x, p.Postal

def dropSerial {n : E → ℕ} :
    {u v : V} → Chain (fun a : Σ e, Fin (n e) => R a.1) u v → Chain R u v
  | _,_, .nil _ => .nil _
  | _,_, .cons e step q => .cons e.1 step (dropSerial q)

theorem dropSerial_spec {n : E → ℕ} (p : Chain (fun a : Σ e, Fin (n e) => R a.1) x y) :
    p.dropSerial.vertices = p.vertices ∧ p.dropSerial.edges = p.edges.map Sigma.fst := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons e h p ih => simp [dropSerial,vertices,edges,ih]

variable [DecidableEq E]

def repeats (p : Chain R x y) (e : E) := p.edges.count e - 1

theorem Postal.count {p : Chain R x x} (h : p.Postal) (e : E) :
    p.edges.count e = p.repeats e + 1 :=
  (Nat.sub_add_cancel (List.count_pos_iff.mpr (h.1 e))).symm

theorem serial_lift (p : Chain R x y) (n : E → ℕ) (le : ∀ e, p.edges.count e ≤ n e) :
    ∃ q : Chain (fun a : Σ e, Fin (n e) => R a.1) x y, q.dropSerial = p ∧ q.Trail ∧
      ∀ e : Σ i, Fin (n i), e ∈ q.edges ↔ e.2.val < p.edges.count e.1 := by
  induction p with
  | nil => exact ⟨.nil _,rfl,.nil,by simp [edges]⟩
  | @cons u v z i h p ih =>
    simp only [edges,List.count_cons,beq_iff_eq] at le
    have b : p.edges.count i < n i := by simpa using le i
    obtain ⟨q,m,t,k⟩ := ih fun e => Nat.le_trans (Nat.le_add_right _ _) (le e)
    let a : Σ j, Fin (n j) := ⟨i,p.edges.count i,b⟩
    refine ⟨.cons a h q,by rw [dropSerial,m],List.nodup_cons.mpr ⟨?_,t⟩,?_⟩
    · rw [k]; exact lt_irrefl _
    rintro ⟨j,f⟩
    rw [edges,List.mem_cons,k,edges,List.count_cons]
    by_cases e : i = j
    · subst j
      simp [a,Fin.ext_iff]
      omega
    simp [e,Ne.symm e,a]

theorem Postal.lift {p : Chain R x x} (h : p.Postal) :
    ∃ q : Chain (fun a : Σ e, Fin (p.repeats e + 1) => R a.1) x x,
      q.EulerCircuit ∧ q.dropSerial = p := by
  obtain ⟨q,m,t,k⟩ := p.serial_lift (fun e => p.repeats e + 1) fun e => (h.count e).le
  have v := q.dropSerial_spec.1
  rw [m] at v
  exact ⟨q,⟨rfl,t,fun e => (k e).mpr (by rw [h.count];exact e.2.isLt),
    fun i => v ▸ h.2 i⟩,m⟩

variable [Fintype E]

theorem count_weight {W : Type*} [AddCommMonoid W] (l : List E) (w : E → W) :
    (l.map w).sum = ∑ e, l.count e • w e := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq,add_smul,
      ite_smul,one_smul,zero_smul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    exact add_comm _ _

theorem weight_decomposition (p : Chain R x x) (h : p.Postal) (w : E → ℝ) :
    p.pathWeight w = ∑ e, w e + ∑ e, (p.repeats e : ℝ) * w e := by
  simp only [pathWeight,count_weight,h.count,add_smul,one_smul,nsmul_eq_mul,sum_add_distrib]
  exact add_comm _ _

theorem base_le (p : Chain R x x) (h : p.Postal) (w : E → ℝ) (pos : ∀ e, 0 ≤ w e) :
    ∑ e, w e ≤ p.pathWeight w := by
  rw [p.weight_decomposition h]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (pos e))

omit [DecidableEq E] in
theorem Euler.optimal {p : Chain R x x} (h : p.Euler) (w : E → ℝ) (pos : ∀ e, 0 ≤ w e) :
    p.OptimalPost w := by
  classical
  refine ⟨h.2,fun _ q b => ?_⟩
  have all : p.edges.toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (h.2.1 i)
  rw [pathWeight,← List.sum_toFinset w h.1,all]
  exact q.base_le b w pos

theorem projections {n : E → ℕ} (q : Chain (fun a : Σ e, Fin (n e + 1) => R a.1) x x)
    (h : q.Euler) : q.dropSerial.Postal ∧ q.dropSerial.repeats = n := by
  have eq (i) : q.dropSerial.edges.count i = n i + 1 := by
    have s := h.sum_eq fun e => if e.1 = i then 1 else 0
    rw [edgeSum,Fintype.sum_sigma] at s
    have ind (l : List (Σ e, Fin (n e + 1))) :
        (l.map Sigma.fst).count i = (l.map (fun e => if e.1 = i then 1 else 0)).sum := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.count_cons,ih,add_comm]
    rw [q.dropSerial_spec.2,ind,s,sum_eq_single_of_mem i (mem_univ _)]
    · simp
    intro e _ ne
    simp [ne]
  refine ⟨⟨fun i => List.count_pos_iff.mp (by rw [eq];omega),?_⟩,?_⟩
  · rw [q.dropSerial_spec.1];exact h.2.2
  funext i
  simp [repeats,eq]

end Chain
end Xu
