import XuGraph.Chapter06.FirstCount
import XuGraph.Chapter06.AutomorphismSum

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

abbrev Labels (n : ℕ) := Perm (Fin (n+1))

def rename (π : Labels n) : Perm (Links n) :=
  (pairMap π).subtypeEquiv (fun z => by
    induction z using Sym2.inductionOn with
    | _ x y =>
      change (x ≠ y) ↔ (π x ≠ π y)
      exact π.injective.ne_iff.symm)

@[simp] theorem rename_val (π : Labels n) (e : Links n) :
    (rename π e).val = Sym2.map π e.val := rfl

theorem moves_most (π : Labels n) (x : Fin (n+1)) (a : x ∈ moved π) :
    n-1 ≤ (bipartiteAbove (fun x (e : Links n) => x ∈ e.val) (moved (rename π)) x).card := by
  let A := (all n).incidentEdges x
  have c : A.card = n := by
    unfold A
    rw [(all n).incident_card (full n).1.1,(all n).complete_degree (full n)]
    simp [order]
  let B := bipartiteAbove (fun x (e : Links n) => x ∈ e.val) (moved (rename π)) x
  have d (e : Links n) (t : e ∈ A \ B) : e.val = s(π x,x) := by
    obtain ⟨u,v⟩ := mem_sdiff.mp t
    have i : x ∈ e.val := (mem_filter.mp u).2
    have j : rename π e = e := Classical.byContradiction fun k =>
      v ((mem_bipartiteAbove _).mpr ⟨mem_moved.mpr k,i⟩)
    have g := congrArg Subtype.val j
    rw [rename_val] at g
    exact (Sym2.mem_and_mem_iff (mem_moved.mp a)).mp
      ⟨by rw [← g]; exact Sym2.mem_map.mpr ⟨x,i,rfl⟩,i⟩
  have w : (A \ B).card ≤ 1 :=
    card_le_one.mpr (fun e u f v => Subtype.ext ((d e u).trans (d f v).symm))
  have j : A.card ≤ (A \ B).card + B.card := card_le_card_sdiff_add_card
  change n-1 ≤ B.card
  omega

theorem moving (π : Labels n) (h : 6*q+1 ≤ n) :
    3*(q*(moved π).card) ≤ (moved (rename π)).card := by
  have l : (moved π).card * (n-1) ≤ (moved (rename π)).card * 2 := by
    apply card_mul_le_card_mul (fun x (e : Links n) => x ∈ e.val) (moves_most π)
    intro e _
    have k : bipartiteBelow (fun x (e : Links n) => x ∈ e.val) (moved π) e ⊆ e.val.toFinset :=
      fun _ t => Sym2.mem_toFinset.mpr ((mem_bipartiteBelow _).mp t).2
    exact le_trans (card_le_card k) (by rw [Sym2.card_toFinset]; split <;> decide)
  have b := Nat.mul_le_mul_left (moved π).card (show 6*q ≤ n-1 by omega)
  nlinarith only [b,l]

theorem few_fixed (h : 6*(512*L+16)+1 ≤ n) :
    L * extra (@rename n) ≤ Fintype.card (Finset (Links n)) := by
  let q := (n-1)/6
  have b : 512*L+16 ≤ q := by unfold q; omega
  refine saving b (by rw [Fintype.card_fin]; unfold q; omega) (by simp) ?_
  exact fun π => moving π (by unfold q; omega)

end DegreeRace

end Xu.UGraph
