import XuGraph.Chapter07.CayleySubgroups
import XuGraph.Chapter07.VertexLambda
import XuGraph.Chapter07.EdgeAtom

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

def MinimalGenerating (S : Finset Γ) : Prop :=
  Generates S ∧ ∀ T, T ⊂ S → ¬ Generates T

theorem MinimalGenerating.independent (g : MinimalGenerating S) (i : x ∈ S) :
    x ∉ Subgroup.closure (↑(S.erase x) : Set Γ) := by
  intro q
  apply g.2 _ (erase_ssubset i)
  apply top_unique
  rw [← show Subgroup.closure (S : Set Γ) = ⊤ from g.1]
  apply (Subgroup.closure_le _).mpr
  intro y j
  by_cases h : y = x
  · rwa [h]
  exact Subgroup.subset_closure (show y ∈ S.erase x from mem_erase.mpr ⟨h,j⟩)

def stepSign (rev : Bool) (x : Γ) : Γ := if rev then x⁻¹ else x

theorem step_mem (rev : Bool) (H : Subgroup Γ) (x : Γ) :
    stepSign rev x ∈ H ↔ x ∈ H := by
  cases rev <;> simp [stepSign]

variable [Fintype Γ] {A : Finset Γ}

theorem inside_closure (a : (digraph S).KAtom A) (i : 1 ∈ A) (j : x ∉ A) :
    subgroup a i ≤ Subgroup.closure (↑(S.erase x) : Set Γ) := by
  rw [← atom_closure a i]
  apply Subgroup.closure_mono
  intro y k
  obtain ⟨v,h⟩ := mem_inter.mp k
  exact mem_erase.mpr ⟨fun u => j (u ▸ h),v⟩

theorem no_collision (g : MinimalGenerating S) (a : (digraph S).KAtom A) (i : 1 ∈ A)
    (rev : Bool) {p q : Γ} (u : p ∈ A) (v : q ∈ A)
    (j : x ∈ S \ A) (k : y ∈ S \ A) (e : p * stepSign rev x = q * stepSign rev y) :
    p = q ∧ x = y := by
  by_cases h : y = x
  · subst y
    exact ⟨mul_right_cancel e,rfl⟩
  obtain ⟨m,l⟩ := mem_sdiff.mp j
  let H := Subgroup.closure (↑(S.erase x) : Set Γ)
  have w := inside_closure a i l
  have t : y ∈ H := Subgroup.subset_closure
    (show y ∈ S.erase x from mem_erase.mpr ⟨h,(mem_sdiff.mp k).1⟩)
  exfalso
  apply g.independent m
  apply (step_mem rev H x).mp
  rw [show stepSign rev x = p⁻¹ * (q * stepSign rev y) by rw [← e,inv_mul_cancel_left]]
  exact H.mul_mem (H.inv_mem (w u)) (H.mul_mem (w v) ((step_mem rev H y).mpr t))

theorem exits_card (g : MinimalGenerating S) (a : (digraph S).KAtom A) (i : 1 ∈ A)
    (rev : Bool) {B : Finset Γ} (e : ∀ p ∈ A, ∀ s ∈ S, p * stepSign rev s ∉ A →
      p * stepSign rev s ∈ B) : A.card * (S \ A).card ≤ B.card := by
  let f (z : Γ × Γ) := z.1 * stepSign rev z.2
  rw [← card_product]
  apply card_le_card_of_injOn f
  · intro z j
    obtain ⟨p,q⟩ := mem_product.mp j
    obtain ⟨u,v⟩ := mem_sdiff.mp q
    apply e _ p _ u
    intro h
    apply v
    apply (step_mem rev (subgroup a i) z.2).mp
    have l := (subgroup a i).mul_mem ((subgroup a i).inv_mem p)
      (show z.1 * stepSign rev z.2 ∈ subgroup a i from h)
    rwa [inv_mul_cancel_left] at l
  intro z j w k h
  obtain ⟨p,q⟩ := mem_product.mp j
  obtain ⟨r,t⟩ := mem_product.mp k
  obtain ⟨r,s⟩ := no_collision g a i rev p r q t h
  exact Prod.ext r s

theorem fringe_bound (g : MinimalGenerating S) (a : (digraph S).KAtom A) (i : 1 ∈ A) :
    A.card * (S \ A).card ≤ (digraph S).vertexConnectivity := by
  rcases DGraph.atom_sign.mp a with h|h
  · rw [← h.1.choose_spec.card]
    exact exits_card g a i false fun p j s k n =>
      DGraph.mem_fringe.mpr ⟨n,p,j,(outgoing S _ _).mpr ⟨s,k,rfl⟩⟩
  rw [← DGraph.reverse_vertex,← (DGraph.reverse_atom.mpr h).1.choose_spec.card]
  exact exits_card g a i true fun p j s k n =>
    DGraph.mem_fringe.mpr ⟨n,p,j,(digraph S).reverse_arc.mpr ((incoming S _ _).mpr ⟨s,k,rfl⟩)⟩

theorem external_step (g : Generates S) (a : (digraph S).KAtom A) (i : 1 ∈ A) :
    (S \ A).Nonempty := by
  by_contra h
  have w : S ⊆ A := by
    intro x j
    by_contra v
    exact h ⟨x,mem_sdiff.mpr ⟨j,v⟩⟩
  have t : Subgroup.closure (S : Set Γ) ≤ subgroup a i :=
    (Subgroup.closure_le _).mpr fun _ j => w j
  rw [show Subgroup.closure (S : Set Γ) = ⊤ from g] at t
  obtain ⟨x,j⟩ := a.outside
  exact j (t (Subgroup.mem_top x))

theorem atom_bound (g : MinimalGenerating S) (a : (digraph S).KAtom A)
    (i : 1 ∈ A) (e : 1 ∉ S) : S.card ≤ (digraph S).vertexConnectivity := by
  refine le_trans ?_ (fringe_bound g a i)
  have h : S ∩ A ⊂ A := ⟨inter_subset_right,fun l => e (mem_inter.mp (l i)).1⟩
  have x := card_lt_card h
  have y := card_pos.mpr (external_step g.1 a i)
  have d := card_sdiff_add_card_inter S A
  nlinarith [Nat.zero_le ((A.card - 1) * ((S \ A).card - 1)),
    Nat.mul_le_mul_left (A.card - 1) y, Nat.sub_add_cancel (show 1 ≤ A.card by omega)]

theorem degree_card [DecidableEq Γ] (e : 1 ∉ S) :
    (digraph S).minDegree = S.card :=
  ((DGraph.transit_min (simple e) (transitive S) 1).1).symm.trans ((regular e 1).1)

theorem minimal_connectivity (g : MinimalGenerating S) (e : 1 ∉ S) :
    (digraph S).vertexConnectivity = S.card := by
  have h := (digraph S).whitney
  have d := degree_card e
  have c := (strong_iff S).mpr g.1
  by_cases p : ∃ x y, x ≠ y ∧ ¬(digraph S).Arc x y
  · obtain ⟨A,a⟩ := DGraph.has_atom c p
    obtain ⟨B,b,i⟩ := atom_at_one a
    have l := atom_bound g b i e
    omega
  push Not at p
  have f := (digraph S).vertex_complete p
  have v := (digraph S).simple_min_le (simple e)
  omega

end Cayley

end
end Xu
