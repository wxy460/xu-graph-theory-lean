import XuGraph.Chapter06.TutteLift
import XuGraph.Chapter01.BipartiteCriterion

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable [Fintype E] [DecidableEq V]

theorem ones_mod :
    D.ModFlow k (fun _ => 1) ↔ ∀ v, D.outDegree v ≡ D.inDegree v [MOD k] := by
  rw [mod_iff]
  simp only [← Int.natCast_modEq_iff,outDegree,inDegree,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero]

theorem PositiveFlow.ones (h : D.PositiveFlow 3 f) :
    ∃ H : DGraph V E, H.underlying = D.underlying ∧ H.ModFlow 3 (fun _ => 1) := by
  let B := univ.filter fun i => f i = 2
  have t : reviseMod 3 B f = fun _ => 1 := by
    funext i
    have := abs_lt.mp (h.1.2 i)
    have := h.2 i
    simp only [reviseMod,B,mem_filter,mem_univ,true_and]
    split <;> omega
  exact ⟨_,D.same_graph B,t ▸ (h.1.1.modFlow 3).revised B⟩

theorem cubic_mod (h : D.underlying.Cubic) :
    D.ModFlow 3 (fun _ => 1) ↔ ∀ v, D.outDegree v = 0 ∨ D.inDegree v = 0 := by
  rw [ones_mod]
  apply forall_congr'
  intro v
  have d := h v
  rw [underlying_degree,degree] at d
  unfold Nat.ModEq
  omega

theorem cubic_bip (h : D.underlying.Cubic) (a : D.ModFlow 3 (fun _ => 1)) :
    D.underlying.Bipartite := by
  let p := fun v => decide (D.outDegree v = 0)
  have rc := (cubic_mod h).mp a
  have sides (e : E) : p (D.tail e) = false ∧ p (D.head e) = true := by
    have i : 1 ≤ D.outDegree (D.tail e) :=
      calc
        1 = (if D.tail e = D.tail e then 1 else 0) := by simp
        _ ≤ _ := single_le_sum (f := fun j => if D.tail j = D.tail e then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ e)
    have j : 1 ≤ D.inDegree (D.head e) :=
      calc
        1 = (if D.head e = D.head e then 1 else 0) := by simp
        _ ≤ _ := single_le_sum (f := fun j => if D.head j = D.head e then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ e)
    exact ⟨decide_eq_false (by omega),decide_eq_true ((rc _).resolve_right (by omega))⟩
  obtain ⟨e⟩ : Nonempty E := by
    by_contra! t
    obtain ⟨v⟩ := D.vertices
    have d := h v
    simp [UGraph.degree] at d
  refine ⟨p,?_,?_⟩
  · rintro (_|_)
    · exact ⟨_,(sides e).1⟩
    exact ⟨_,(sides e).2⟩
  rintro x y ⟨i,r⟩
  change s(D.tail i,D.head i) = s(x,y) at r
  rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [(sides i).1,(sides i).2]

end DGraph

namespace UGraph
variable [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
theorem two_sides (h : G.Bipartite) :
    ∃ D, G.IsOrientation D ∧ ∃ p : V → Bool, ∀ i, p (D.tail i) = false ∧ p (D.head i) = true := by
  obtain ⟨p,_,c⟩ := h
  obtain ⟨D,rfl⟩ : ∃ D, G.IsOrientation D := ⟨_,G.orient_valid (fun _ => false)⟩
  let B := univ.filter fun i => p (D.tail i) = true
  refine ⟨_,D.same_graph B,p,fun i => ?_⟩
  have n := c (D.tail i) (D.head i) ⟨i,rfl⟩
  change p (if i ∈ B then (D.ends i).swap else D.ends i).1 = false ∧
    p (if i ∈ B then (D.ends i).swap else D.ends i).2 = true
  cases r : p (D.tail i) <;> cases s : p (D.head i) <;> simp_all [B,DGraph.tail,DGraph.head]

theorem Cubic.orient_mod (h : G.Cubic) (t : G.Bipartite) :
    ∃ D, G.IsOrientation D ∧ D.ModFlow 3 (fun _ => 1) := by
  obtain ⟨D,rfl,p,a⟩ := two_sides t
  refine ⟨D,rfl,(DGraph.cubic_mod h).mpr (fun v => ?_)⟩
  cases r : p v
  · right
    unfold DGraph.inDegree
    apply sum_eq_zero
    intro i _
    rw [if_neg (show D.head i ≠ v by intro j;rw [← j,(a i).2] at r;contradiction)]
  left
  unfold DGraph.outDegree
  apply sum_eq_zero
  intro i _
  rw [if_neg (show D.tail i ≠ v by intro j;rw [← j,(a i).1] at r;contradiction)]

variable [Fintype V]

theorem three_orientation : G.HasNZFlow 3 ↔ ∃ D, G.IsOrientation D ∧
    ∀ v, D.outDegree v ≡ D.inDegree v [MOD 3] := by
  constructor
  · intro u
    obtain ⟨D,rfl,f,h⟩ := nz_iff_positive.mp u
    obtain ⟨H,r,t⟩ := DGraph.PositiveFlow.ones h
    exact ⟨H,r,DGraph.ones_mod.mp t⟩
  rintro ⟨D,o,r⟩
  exact (nz_iff_mod (by decide : 0 < 3)).mpr ⟨D,o,_,DGraph.ones_mod.mpr r,fun _ => by decide⟩

theorem Cubic.three_flow (h : G.Cubic) : G.HasNZFlow 3 ↔ G.Bipartite := by
  rw [three_orientation]
  constructor
  · rintro ⟨D,rfl,t⟩
    exact DGraph.cubic_bip h (DGraph.ones_mod.mpr t)
  intro t
  obtain ⟨D,o,q⟩ := h.orient_mod t
  exact ⟨D,o,DGraph.ones_mod.mp q⟩

end UGraph

end
end Xu
