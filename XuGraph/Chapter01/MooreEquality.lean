import XuGraph.Chapter01.MooreExamples
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

namespace Xu
open Finset

theorem directedMoore_succ (d k : ℕ) :
    directedMoore d (k+1) = d * directedMoore d k + 1 := by
  unfold directedMoore
  rw [sum_range_succ',mul_sum]
  simp only [pow_succ',pow_zero]

namespace DGraph
variable {V E : Type*} (D : DGraph V E) {k d : ℕ}

abbrev BoundedWalk (x : V) (k : ℕ) := Σ y, {p : D.DirectedWalk x y // p.length ≤ k}

def prepend (x : V) (k : ℕ) :
    Option (Σ a : {e // D.tail e = x}, D.BoundedWalk (D.head a.val) k) →
      D.BoundedWalk x (k+1)
  | none => ⟨x,.nil x,Nat.zero_le _⟩
  | some ⟨a,y,p,h⟩ =>
    ⟨y,.cons a.val (Prod.ext a.property rfl) p,Nat.succ_le_succ h⟩

theorem prepend_surjective (x : V) (k : ℕ) : Function.Surjective (D.prepend x k) := by
  rintro ⟨y,p,h⟩
  cases p with
  | nil => exact ⟨none,rfl⟩
  | @cons _ z _ e a p =>
    have eq : D.head e = z := congrArg Prod.snd a
    subst z
    exact ⟨some ⟨⟨e,congrArg Prod.fst a⟩,y,p,Nat.le_of_succ_le_succ h⟩,rfl⟩

theorem onto_of_diameter (h : D.diameter ≤ k) (x : V) :
    Function.Surjective (fun p : D.BoundedWalk x k => p.1) := by
  intro y
  obtain ⟨p,hp⟩ := Chain.distance_le_iff.mp (Chain.diameter_le.mp h x y)
  exact ⟨⟨y,p,hp⟩,rfl⟩

variable [Fintype E] [DecidableEq V]

theorem walks_succ (x : V) (k d : ℕ)
    [∀ y, Fintype (D.BoundedWalk y k)]
    (ih : ∀ y, Fintype.card (D.BoundedWalk y k) ≤ directedMoore d k) :
    ∃ _ : Fintype (D.BoundedWalk x (k+1)),
      Fintype.card (D.BoundedWalk x (k+1)) ≤ D.outDegree x * directedMoore d k + 1 := by
  classical
  letI := Fintype.ofSurjective _ (D.prepend_surjective x k)
  refine ⟨inferInstance,(Fintype.card_le_of_surjective _ (D.prepend_surjective x k)).trans ?_⟩
  rw [Fintype.card_option,Fintype.card_sigma]
  apply Nat.add_le_add_right
  refine (sum_le_sum (fun a _ => ih (D.head a.val))).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_subtype,card_filter,outDegree]

theorem walks_bound (h : ∀ x, D.outDegree x ≤ d) (k : ℕ) (x : V) :
    ∃ _ : Fintype (D.BoundedWalk x k), Fintype.card (D.BoundedWalk x k) ≤ directedMoore d k := by
  classical
  induction k generalizing x with
  | zero =>
    let f : Unit → D.BoundedWalk x 0 := fun _ => ⟨x,.nil x,le_rfl⟩
    have surj : Function.Surjective f := by
      rintro ⟨y,p,hp⟩
      cases p with
      | nil => exact ⟨(),rfl⟩
      | cons e a q => exact (Nat.not_succ_le_zero q.length hp).elim
    letI := Fintype.ofSurjective f surj
    exact ⟨inferInstance,(Fintype.card_le_of_surjective _ surj).trans (by simp [directedMoore])⟩
  | succ k ih =>
    choose inst bound using ih
    letI := inst
    obtain ⟨ft,up⟩ := D.walks_succ x k d bound
    exact ⟨ft,up.trans (by rw [directedMoore_succ];gcongr;exact h _)⟩

variable [Fintype V]

theorem moore_out_le (h : D.Moore d k) (x : V) : D.outDegree x ≤ d :=
  (show D.outDegree x ≤ D.maxOut from le_sup' _ (mem_univ _)).trans
    ((le_max_left _ D.maxIn).trans h.1.1.le)

theorem moore_regular_succ (h : D.Moore d (k+1)) : D.Regular d := by
  have out (x : V) : D.outDegree x = d := by
    choose inst bound using D.walks_bound (D.moore_out_le h) k
    letI := inst
    obtain ⟨ft,up⟩ := D.walks_succ x k d bound
    have low : D.order ≤ D.outDegree x * directedMoore d k + 1 :=
      (Fintype.card_le_of_surjective _ (D.onto_of_diameter h.1.2 x)).trans up
    rw [h.2,directedMoore_succ] at low
    have pos : 0 < directedMoore d k := by
      unfold directedMoore
      rw [sum_range_succ']
      simp
    exact le_antisymm (D.moore_out_le h x)
      (le_of_mul_le_mul_right (Nat.le_of_succ_le_succ low) pos)
  have inc (x : V) (_ : x ∈ univ) : D.inDegree x ≤ D.outDegree x := by
    rw [out]
    exact (show D.inDegree x ≤ D.maxIn from le_sup' _ (mem_univ _)).trans
      ((le_max_right D.maxOut _).trans h.1.1.le)
  exact fun x => ⟨out x,((sum_eq_sum_iff_of_le inc).mp
    (D.degree_sums.2.trans D.degree_sums.1.symm) x (mem_univ _)).trans (out x)⟩

theorem moore_regular (h : D.Moore d k) : D.Regular d := by
  cases k with
  | succ k => exact D.moore_regular_succ h
  | zero =>
    haveI := D.vertices
    have unique (x y : V) : x = y :=
      Chain.distance_zero.mp (le_antisymm (by simpa using Chain.diameter_le.mp h.1.2 x y) bot_le)
    have reg : D.Regular (Fintype.card E) := by
      intro x
      simp [outDegree,inDegree,unique (D.tail _) x,unique (D.head _) x]
    rw [← h.1.1,D.max_of_regular reg]
    exact reg

theorem zero_moore_loop : (cycleGraph 0).Moore 1 0 ∧ ¬ (cycleGraph 0).Simple :=
  ⟨cycle_moore 0,fun h => h.1 0 rfl⟩

theorem moore_walk_unique (h : D.Moore d k) {x y : V} (p q : D.DirectedWalk x y)
    (hp : p.length ≤ k) (hq : q.length ≤ k) : p = q := by
  obtain ⟨ft,up⟩ := D.walks_bound (D.moore_out_le h) k x
  have surj := D.onto_of_diameter h.1.2 x
  have eq := le_antisymm (up.trans h.2.ge) (Fintype.card_le_of_surjective _ surj)
  have inj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,eq⟩).1
  have e : (⟨y,p,hp⟩ : D.BoundedWalk x k) = ⟨y,q,hq⟩ := inj rfl
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2)

theorem moore_path (h : D.Moore d k) (x y : V) :
    ∃! p : D.DirectedWalk x y, p.Path ∧ p.length ≤ k := by
  have le : D.distance x y ≤ k := Chain.diameter_le.mp h.1.2 x y
  obtain ⟨p,path,eq⟩ := Chain.shortest_exists D.compatible (ne_top_of_le_ne_top (ENat.coe_ne_top _) le)
  have hp : p.length ≤ k := ENat.coe_le_coe.mp (eq.le.trans le)
  exact ⟨p,⟨path,hp⟩,fun q hq => D.moore_walk_unique h q p hq.2 hp⟩

theorem moore_no_cycle (h : D.Moore d k) {x : V} (p : D.DirectedWalk x x)
    (pos : 0 < p.length) : k < p.length := by
  by_contra! le
  have eq := D.moore_walk_unique h p (.nil x) le (Nat.zero_le _)
  rw [eq] at pos
  exact (lt_irrefl 0 pos)

theorem moore_simple (h : D.Moore d (k+1)) : D.Simple := by
  constructor
  · intro e l
    let p : D.DirectedWalk (D.tail e) (D.tail e) :=
      .cons e (show D.ends e = (D.tail e,D.tail e) from
        Prod.ext rfl (Eq.symm (show D.tail e = D.head e from l))) (.nil _)
    exact Nat.not_lt_of_ge (show p.length ≤ k+1 from Nat.succ_le_succ (Nat.zero_le _))
      (D.moore_no_cycle h p (by exact Nat.zero_lt_succ _))
  · intro a b ab
    let p : D.DirectedWalk (D.tail a) (D.head a) := .cons a rfl (.nil _)
    let q : D.DirectedWalk (D.tail a) (D.head a) := .cons b ab.symm (.nil _)
    have eq := D.moore_walk_unique h p q (Nat.succ_le_succ (Nat.zero_le _))
      (Nat.succ_le_succ (Nat.zero_le _))
    exact (List.cons.inj (congrArg Chain.edges eq)).1

end DGraph
end Xu
