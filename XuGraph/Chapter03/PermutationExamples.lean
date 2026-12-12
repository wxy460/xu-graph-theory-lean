import XuGraph.Chapter03.Dihedral
import XuGraph.Chapter03.SmallPlanar
import Mathlib.Data.List.Permutation

namespace Xu.UGraph.Prism
open Finset

def turn : Equiv.Perm (Fin 4) := ⟨![1,2,0,3],![2,0,1,3],by unfold Function.LeftInverse;decide,by
  unfold Function.RightInverse Function.LeftInverse;decide⟩

theorem not_dihedral (f : Fin 4 ≃ Fin 4) : ¬Dihedral f turn := by
  rintro ⟨a,h|h⟩
  · have r : ∀ a i : Fin 4, a + (a + (a + (a+i))) = i := by decide
    obtain ⟨i,m⟩ := f.surjective 0
    have k : turn (turn (turn (turn (f i)))) = f i := by rw [h,h,h,h,r]
    rw [m] at k
    exact (by decide : turn (turn (turn (turn 0))) ≠ 0) k
  have r : ∀ a i : Fin 4, a - (a-i) = i := by decide
  obtain ⟨i,m⟩ := f.surjective 0
  have k : turn (turn (f i)) = f i := by rw [h,h,r]
  rw [m] at k
  exact (by decide : turn (turn 0) ≠ 0) k

abbrev dots := emptyGraph (Fin 4)

theorem disconnected_counter : dots.Planar ∧ dots.Outerplanar ∧ (∀ v, dots.ConnectedVertex v) ∧
    ¬dots.Connected ∧ (dots.permutationGraph turn).Planar ∧
    ∀ f : Fin 4 ≃ Fin 4, ¬Dihedral f turn := by
  have inj : Function.Injective (Quotient.mk dots.related) := by
    intro u v e
    have m := Quotient.exact e
    induction m with
    | refl => rfl
    | tail _ a => obtain ⟨e,_⟩ := a;exact e.elim
  have x : Nat.card (Fin 4) ≤ dots.components := Nat.card_le_card_of_injective _ inj
  refine ⟨planar_small_order (by decide), (outer_iff_apex _).mpr (planar_small_size (by
    simp [size])),?_,?_,planar_small_size (by simp [size]),not_dihedral⟩
  · intro v
    have b : dots.componentsAfter v ≤ Nat.card {u // u ≠ v} :=
      Nat.card_le_card_of_surjective (Quotient.mk (dots.withoutVertex v)) Quotient.mk_surjective
    exact not_lt.mpr (b.trans ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans x))
  intro h
  rw [dots.connected_iff_one.mp h,Nat.card_fin] at x
  omega

variable {n : ℕ}

theorem regular_polygon (σ : Equiv.Perm (Idx n)) :
    ((cycleGraph (n+2)).permutationGraph σ).Planar ↔
      ∀ i, σ i + 1 = σ (i+1) ∨ σ (i+1)+1 = σ i := by
  let G := cycleGraph (n+2)
  have a := Wheel.rim_hamiltonian n
  have b : G.Block := ⟨G.hamilton_connected a,G.hamilton_no_cut a⟩
  have c : G.HamiltonEdges univ := ⟨Wheel.rim_cycle n,card_univ⟩
  have m : (G.onEdges univ).PolygonOrder (n := n) (Equiv.refl _) :=
    polygon_of_steps (by simp [size]) fun i => ⟨⟨i,mem_univ _⟩,rfl⟩
  constructor
  · intro p i
    exact (rim_adj _ _).mp (show G.Adj (σ i) (σ (i+1)) from by
      obtain ⟨e,h⟩ := forward (Wheel.simple_rim n) b.robust.2.1 c p
        (a := i) (b := i+1) ⟨⟨i,mem_univ _⟩,rfl⟩
      exact ⟨e.val,h⟩)
  intro h
  apply sufficient (Wheel.simple_rim n) (by simp [order]) b.robust (Wheel.outer n) c
  rw [dihedral_iff m]
  exact ⟨σ 0,rotation_or_reflection σ σ.injective h⟩

def breaks (a : Fin 5 → Fin 5) :=
  (List.finRange 5).filter fun i => decide (a i + 1 ≠ a (i+1) ∧ a (i+1)+1 ≠ a i)

theorem test_correct (σ : Equiv.Perm (Fin 5)) :
    breaks σ = [] ↔ ((cycleGraph 4).permutationGraph σ).Planar := by
  rw [regular_polygon (n := 2)]
  simp [breaks,List.filter_eq_nil_iff]
  exact forall_congr' fun _ => or_iff_not_imp_left.symm

def catalogue := (List.finRange 5).permutations'.map fun p =>
  (p,breaks (fun i => p[i.val]?.getD 0))

theorem catalogue_complete (σ : Equiv.Perm (Fin 5)) :
    ((List.finRange 5).map σ,breaks σ) ∈ catalogue := by
  refine List.mem_map.mpr ⟨_,List.mem_permutations'.mpr σ.map_finRange_perm,?_⟩
  have h : (fun i : Fin 5 => ((List.finRange 5).map σ)[i.val]?.getD 0) = σ := by
    funext i
    rw [List.getElem?_eq_getElem (by simp)]
    simp
    rfl
  simp only [h]

theorem catalogue_unique : (catalogue.map Prod.fst).Nodup := by
  have m := (List.permutations_perm_permutations' (List.finRange 5)).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_finRange 5))
  simpa [catalogue,List.map_map,Function.comp_def] using m

set_option maxHeartbeats 1600000 in
theorem catalogue_counts : catalogue.length = 120 ∧
    (catalogue.filter (fun p => p.2.isEmpty)).length = 10 := by decide +kernel

theorem petersen_obstructions : breaks pentagon = [0,1,2,3,4] := by decide

end Xu.UGraph.Prism
