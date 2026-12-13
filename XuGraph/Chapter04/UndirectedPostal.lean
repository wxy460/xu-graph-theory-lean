import XuGraph.Chapter04.PostalRoutes
import XuGraph.Chapter01.OddCycleCounts

namespace Xu
open Finset
variable {V E : Type*} {x : V}

namespace UGraph
variable (G : UGraph V E) [DecidableEq V] [DecidableEq E] [Fintype E]

def postalCopies (n : E → ℕ) : UGraph V (Σ i, Fin (n i + 1)) :=
  ⟨G.vertices,fun a => G.ends a.1⟩

def oddCopies (n : E → ℕ) := univ.filter (fun i => n i % 2 = 1)

def singleCopies (F : Finset E) (i : E) : ℕ := if i ∈ F then 1 else 0

def repeatedEdges (p : G.Walk x x) := univ.filter fun i => 0 < p.repeats i

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem connected_duplicate (c : G.Connected) (n : E → ℕ) : (G.postalCopies n).Connected :=
  fun a b => Relation.ReflTransGen.mono (r := G.Adj) (p := (G.postalCopies n).Adj)
    (fun _ _ ⟨e,h⟩ => ⟨⟨e,0⟩,h⟩) (c a b)

theorem copies_even_iff (n : E → ℕ) :
    (G.postalCopies n).EvenGraph ↔ G.EvenOn (oddCopies n)ᶜ := by
  apply forall_congr'
  intro v
  have deg : (G.postalCopies n).degree v =
      ∑ e, (n e + 1) * multiplicity v (G.ends e) := by
    simp [degree,postalCopies,Fintype.sum_sigma]
  rw [deg,degreeOn,even_sum_iff_even_card_odd,even_sum_iff_even_card_odd]
  apply iff_of_eq
  congr 2
  ext e
  simp only [oddCopies,mem_filter,mem_univ,true_and,mem_compl,Nat.odd_mul]
  simp only [Nat.odd_iff]
  omega

theorem post_even (p : G.Walk x x) (h : p.Postal) : G.EvenOn (oddCopies p.repeats)ᶜ := by
  obtain ⟨q,⟨_,e⟩,_⟩ := h.lift
  exact (G.copies_even_iff _).mp (((G.postalCopies _).euler_iff.mp ⟨x,q,e⟩).2)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem connected_of_post (p : G.Walk x x) (h : p.Postal) : G.Connected := by
  classical
  obtain ⟨q,⟨_,e⟩,_⟩ := h.lift
  have co := (G.postalCopies p.repeats).connected_of_euler
    ⟨x,x,q,e⟩
  exact fun u v => Relation.ReflTransGen.mono (p := G.Adj) (fun _ _ ⟨a,g⟩ => ⟨a.1,g⟩) (co u v)

omit [DecidableEq V] in
theorem odds_single (F : Finset E) : oddCopies (singleCopies F) = F := by
  ext i
  by_cases m : i ∈ F <;> simp [oddCopies,singleCopies,m]

theorem post_of_even (c : G.Connected) {F : Finset E} (ev : G.EvenOn Fᶜ) (r : V) :
    ∃ p : G.Walk r r, p.Postal ∧ p.repeats = singleCopies F := by
  have b := (G.copies_even_iff (singleCopies F)).mpr (by rwa [odds_single])
  obtain ⟨q,e⟩ := ((G.postalCopies _).euler_iff.mpr
    ⟨G.connected_duplicate c _,b⟩).at_vertex r
  exact ⟨_,Chain.projections (R := G.step) (n := singleCopies F) q e⟩

theorem has_post_iff : Chain.HasPost G.step ↔ G.Connected := by
  constructor
  · rintro ⟨x,p,h⟩
    exact G.connected_of_post p h
  intro c
  obtain ⟨x⟩ := G.vertices
  obtain ⟨p,h,_⟩ := G.post_of_even c (F := univ) (fun v => by simp [degreeOn]) x
  exact ⟨x,p,h⟩

omit [DecidableEq V] in
theorem single_weight (w : E → ℝ) (F : Finset E) :
    ∑ e, (singleCopies F e : ℝ) * w e = ∑ e ∈ F, w e := by
  have eq : univ.filter (· ∈ F) = F := by ext; simp
  calc
    _ = ∑ e ∈ univ.filter (· ∈ F), w e := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases m : i ∈ F <;> simp [singleCopies,m]
    _ = _ := by rw [eq]

omit [DecidableEq V] in
theorem odds_cost (w : E → ℝ) (pos : ∀ e, 0 < w e) (n : E → ℕ) :
    (∑ e ∈ oddCopies n, w e) ≤ ∑ e, (n e : ℝ) * w e ∧
    ((∑ e, (n e : ℝ) * w e) ≤ ∑ e ∈ oddCopies n, w e → ∀ i, n i ≤ 1) := by
  rw [← single_weight]
  have le (e : E) (_ : e ∈ (univ : Finset E)) :
      (singleCopies (oddCopies n) e : ℝ) * w e ≤ n e * w e := by
    apply mul_le_mul_of_nonneg_right _ (pos e).le
    apply Nat.cast_le.mpr
    simp [singleCopies,oddCopies]
    split <;> omega
  refine ⟨sum_le_sum le,fun a i => ?_⟩
  by_contra! lt
  apply (not_lt.mpr a)
  refine sum_lt_sum le ⟨i,mem_univ _,mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ?_) (pos i)⟩
  unfold singleCopies
  split <;> omega

omit [DecidableEq V] in
theorem single_repeat (p : G.Walk x x) (h : ∀ e, p.repeats e ≤ 1) :
    p.repeats = singleCopies (G.repeatedEdges p) ∧ oddCopies p.repeats = G.repeatedEdges p := by
  have eq : p.repeats = singleCopies (G.repeatedEdges p) := by
    funext i
    have k := h i
    simp only [singleCopies,repeatedEdges,mem_filter,mem_univ,true_and]
    split <;> omega
  exact ⟨eq,(congrArg oddCopies eq).trans (odds_single _)⟩

def LightestRepeats (w : E → ℝ) (F : Finset E) :=
  G.EvenOn Fᶜ ∧ ∀ H : Finset E, G.EvenOn Hᶜ → (∑ e ∈ F, w e) ≤ ∑ e ∈ H, w e

theorem minimum_repeats (p : G.Walk x x) (h : p.Postal) (w : E → ℝ) (pos : ∀ e, 0 < w e) :
    p.OptimalPost w ↔ (∀ e, p.repeats e ≤ 1) ∧ G.LightestRepeats w (G.repeatedEdges p) := by
  have ev := G.post_even p h
  constructor
  · intro opt
    have best (H : Finset E) (ok : G.EvenOn Hᶜ) :
        ∑ e, (p.repeats e : ℝ) * w e ≤ ∑ e ∈ H, w e := by
      obtain ⟨q,a,b⟩ := G.post_of_even (G.connected_of_post p h) ok x
      have le := opt.2 q a
      rw [p.weight_decomposition h,q.weight_decomposition a,b,single_weight] at le
      exact le_of_add_le_add_left le
    have cap := (odds_cost w pos p.repeats).2 (best _ ev)
    obtain ⟨e,o⟩ := G.single_repeat p cap
    rw [o] at ev
    refine ⟨cap,ev,?_⟩
    simpa only [e,single_weight] using best
  rintro ⟨cap,_,le⟩
  refine ⟨h,fun _ q a => ?_⟩
  rw [p.weight_decomposition h,q.weight_decomposition a,(G.single_repeat p cap).1,single_weight]
  exact add_le_add_right ((le _ (G.post_even q a)).trans (odds_cost w pos _).1) _

end UGraph
end Xu
