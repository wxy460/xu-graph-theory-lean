import XuGraph.Chapter04.PostalDecomposition

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq V]

def follows (y : V) : V → List E → Bool
  | x,[] => decide (x = y)
  | x,i :: l => decide (D.tail i = x) && follows y (D.head i) l

theorem follows_walk {x y : V} {l : List E} (h : D.follows y x l) :
    ∃ p : D.DirectedWalk x y, p.edges = l := by
  induction l generalizing x with
  | nil =>
    simp only [follows,decide_eq_true_eq] at h
    subst x;exact ⟨.nil _,rfl⟩
  | cons i l ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨p,e⟩ := ih h.2
    exact ⟨.cons i (y := D.head i) (Prod.ext h.1 rfl) p,congrArg (List.cons _) e⟩

variable [Fintype E] [Fintype V]

noncomputable def postalPlan (n : E → ℕ) := D.extendPost fun i => (n i : ℝ)
noncomputable def postTable (w : E → ℕ) := D.postCosts (fun i => (w i : ℝ))

theorem post_plan_spec (n w : E → ℕ) (π : V → ℤ) (lo hi : ℤ)
    (b : (D.postalCopies n).Balanced)
    (cap : ∀ i, n i ≤ D.postalDemand)
    (range : ∀ v, lo ≤ π v ∧ π v ≤ hi)
    (price : ∀ i, π (D.head i) - π (D.tail i) ≤ w i ∧
      (0 < n i → π (D.head i) - π (D.tail i) = w i)) :
    (D.postTable w).Optimal (D.postalPlan n) ∧ D.postalNet.value (D.postalPlan n) = D.postalDemand ∧
      (D.postTable w).cost (D.postalPlan n) = ↑(∑ i, n i * w i) := by
  obtain ⟨a,t⟩ := D.flow_from_copies (fun i => (w i : ℝ)) b
  have v : D.postalNet.Flow (D.postalPlan n) := by
    refine ⟨fun e => ⟨(a.1 e).1,?_⟩,a.2⟩
    rcases e with i|j|j
    · exact Nat.cast_le.mpr ((cap _).trans (Nat.le_succ _))
    · exact le_rfl
    exact le_rfl
  let P : V ⊕ Bool → ℝ := Sum.elim (fun x => ↑(π x)) (fun s => if s then hi else lo)
  refine ⟨⟨(D.postalNet.optimal_of_equal _ v D.startPost (t.trans D.postal_ends.1.symm)).1,
    (D.postTable w).cheapest_of_prices (π := P) v ((D.postTable w).prices_iff.mpr ⟨?_,?_⟩)⟩,t,?_⟩
  · rintro (i|j|j) r
    · change (π (D.head i) : ℝ) - π (D.tail i) ≤ w i
      exact_mod_cast (price i).1
    · exact (lt_irrefl _ r).elim
    exact (lt_irrefl _ r).elim
  · rintro (i|j|j) r
    · change (w i : ℝ) ≤ ↑(π (D.head i)) - π (D.tail i)
      have p := ((price i).2 (Nat.cast_pos.mp r)).ge
      exact_mod_cast p
    · change (0 : ℝ) ≤ ↑(π j) - lo
      exact sub_nonneg.mpr (Int.cast_le.mpr (range j).1)
    change (0 : ℝ) ≤ (hi : ℝ) - ↑(π j)
    exact sub_nonneg.mpr (Int.cast_le.mpr (range j).2)
  unfold postTable
  rw [post_cost]
  simp [postalPlan,extendPost]

variable [DecidableEq E]

theorem post_certificate (r : V) (l : List E) (w n : E → ℕ) (π : V → ℤ) (lo hi : ℤ)
    (tour : D.follows r r l) (all : ∀ v, v ∈ r :: l.map D.head)
    (k : ∀ e, l.count e = n e + 1) (pos : ∀ e, 0 < w e)
    (cap : ∀ i, n i ≤ D.postalDemand)
    (range : ∀ v, lo ≤ π v ∧ π v ≤ hi)
    (price : ∀ i, π (D.head i) - π (D.tail i) ≤ w i ∧
      (0 < n i → π (D.head i) - π (D.tail i) = w i)) :
    (D.postTable w).Optimal (D.postalPlan n) ∧
      (D.postTable w).BestUnbounded (internalArcs V E) (D.postalPlan n) ∧
      D.postalNet.value (D.postalPlan n) = D.postalDemand ∧
      (D.postTable w).cost (D.postalPlan n) = ↑(∑ i, n i * w i) ∧
      ∃ p : D.DirectedWalk r r, p.edges = l ∧ p.repeats = n ∧
        p.OptimalPost (fun e => ↑(w e)) ∧ p.pathWeight (fun e => (w e : ℝ)) = ↑((l.map w).sum) := by
  obtain ⟨p,t⟩ := D.follows_walk tour
  have u : p.Postal := by
    refine ⟨fun e => List.count_pos_iff.mp (by rw [t,k];omega),?_⟩
    rw [D.head_sequence,t];exact all
  have rep : p.repeats = n := by funext i;simp [Chain.repeats,t,k]
  have s := D.post_strong ⟨_,p,u⟩
  have c : D.Connected := fun x y =>
    Relation.ReflTransGen.mono (r := D.Arc) (p := D.Adj) (fun _ _ a => Or.inl a) (s x y)
  have b := D.balanced_post p u
  rw [rep] at b
  obtain ⟨o,v,cost⟩ := D.post_plan_spec n w π lo hi b cap range price
  have h : ∀ e, (0 : ℝ) < ↑(w e) := fun e => Nat.cast_pos.mpr (pos _)
  refine ⟨o,D.post_unbounded s h o,v,cost,p,t,rep,(D.duplicate_criterion c _ p u).mpr ?_,?_⟩
  · rw [rep]; exact D.copies_optimal s h o n fun _ => rfl
  simp [Chain.pathWeight,t,Function.comp_def]

end Xu.DGraph
