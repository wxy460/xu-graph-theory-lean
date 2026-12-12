import XuGraph.Chapter01.Blocks
import Mathlib.Data.ZMod.Basic

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E)

theorem bridge_cut {e : E} (h : G.Bridge e) : ∃ S, G.cut S = {e} := by
  let H := G.deletedEdge e
  by_contra no
  have incl (x y : V) (a : G.Adj x y) : Relation.ReflTransGen H.Adj x y := by
    apply (H.reach_iff_cut x y).mpr
    intro S hx hy
    by_contra empty
    apply no
    refine ⟨S,Set.Subset.antisymm ?_ ?_⟩
    · rintro f ⟨u,hu,v,hv,r⟩
      by_contra ne
      exact empty ⟨⟨f,ne⟩,u,hu,v,hv,r⟩
    · apply Set.singleton_subset_iff.mpr
      obtain ⟨f,r⟩ := a
      by_cases eq : f = e
      · subst f
        exact ⟨x,hx,y,hy,r⟩
      exact (empty ⟨⟨f,eq⟩,x,hx,y,hy,r⟩).elim
  have eq : G.related = H.related := by
    apply Setoid.ext
    intro x y
    constructor
    · exact fun r => Relation.ReflTransGen.lift' id incl r
    · exact fun r => Relation.ReflTransGen.mono (r := H.Adj) (p := G.Adj)
        (fun _ _ ⟨a,ha⟩ => ⟨a.val,ha⟩) r
  change G.components < H.components at h
  unfold components at h
  rw [eq] at h
  exact lt_irrefl _ h

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype E] [Fintype V] in
theorem weighted_pair {k : ℕ} (f : V → ZMod k) (S : Finset V) (u v : V) :
    ∑ x ∈ S, (multiplicity x s(u,v) : ZMod k) * f x =
      (if u ∈ S then f u else 0) + (if v ∈ S then f v else 0) := by
  simp [multiplicity,add_mul,sum_add_distrib,ite_mul]

theorem no_bridge_weight {k : ℕ} (f : V → ZMod k) (nz : ∀ x, f x ≠ 0)
    (cancel : ∀ x y, G.Adj x y → f x + f y = 0)
    (div : ∀ x, k ∣ G.degree x) (e : E) : ¬G.Bridge e := by
  classical
  intro h
  obtain ⟨S,cut⟩ := G.bridge_cut h
  obtain ⟨u,hu,v,hv,he⟩ := (show e ∈ G.cut S by rw [cut];exact rfl)
  let F (a : E) := ∑ x ∈ S.toFinset, (multiplicity x (G.ends a) : ZMod k) * f x
  have main : F e = f u := by
    have nv : v ∉ S := hv
    simp [F,he,weighted_pair,hu,nv]
  have other (a : E) (ne : a ≠ e) : F a = 0 := by
    obtain ⟨⟨x,y⟩,r⟩ := Sym2.mk_surjective (G.ends a)
    change s(x,y) = G.ends a at r
    have adj : G.Adj x y := ⟨a,r.symm⟩
    have iff : x ∈ S ↔ y ∈ S := by
      constructor
      · intro hx
        by_contra hy
        apply ne
        change a ∈ ({e} : Set E)
        rw [← cut]
        exact ⟨x,hx,y,hy,r.symm⟩
      · intro hy
        by_contra hx
        apply ne
        change a ∈ ({e} : Set E)
        rw [← cut]
        exact ⟨y,hy,x,hx,r.symm.trans (Sym2.eq_swap ..)⟩
    unfold F
    rw [← r,weighted_pair]
    by_cases mem : y ∈ S <;> simp [iff,mem,cancel x y adj]
  have zero : ∑ a, F a = 0 := by
    unfold F
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← sum_mul,← Nat.cast_sum]
    change (G.degree x : ZMod k) * f x = 0
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (div x),zero_mul]
  rw [sum_eq_single_of_mem e (mem_univ _) (fun a _ ne => other a ne),main] at zero
  exact nz u zero

theorem even_no_bridge (h : G.EvenGraph) (e : E) : ¬G.Bridge e :=
  G.no_bridge_weight (k := 2) (fun _ => 1) (fun _ => one_ne_zero)
    (fun _ _ _ => by change (1 : ZMod 2) + 1 = 0; decide) (fun x => even_iff_two_dvd.mp (h x)) e

theorem regular_bipartite_no_bridge {k : ℕ} (hk : 2 ≤ k) (h : G.Regular k)
    (b : G.Bipartite) (e : E) : ¬G.Bridge e := by
  obtain ⟨color,_,diff⟩ := b
  haveI : Nontrivial (ZMod k) := ZMod.nontrivial_iff.mpr (by omega)
  let f (x : V) : ZMod k := if color x then 1 else -1
  refine G.no_bridge_weight f (fun x => ?_) (fun x y a => ?_) (fun x => (h x).symm ▸ dvd_refl k) e
  · unfold f; split <;> simp
  · have ne := diff x y a
    unfold f
    cases hx : color x <;> cases hy : color y <;> simp_all only [ne_eq,not_true_eq_false,
      Bool.false_eq_true,if_false,if_true,add_neg_cancel,neg_add_cancel]

end Xu.UGraph
