import XuGraph.Chapter01.Tournaments
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Xu.UGraph
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : UGraph V E)

abbrev TailSlots := Σ x, Fin (G.degree x / 2)

theorem tail_slots_count (h : G.EvenGraph) : Fintype.card E = Fintype.card G.TailSlots := by
  have twice : 2 * Fintype.card G.TailSlots = 2 * G.size := by
    rw [← G.handshaking,Fintype.card_sigma,mul_sum]
    exact sum_congr rfl fun x _ => by
      rw [Fintype.card_fin,Nat.mul_div_cancel' (even_iff_two_dvd.mp (h x))]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) twice.symm

theorem tail_assignment (h : G.EvenGraph) :
    ∃ f : E ≃ G.TailSlots, ∀ e, G.Inc e (f e).1 := by
  classical
  let T := fun e => univ.filter (fun p : G.TailSlots => G.Inc e p.1)
  have hall (S : Finset E) : #S ≤ #(S.biUnion T) := by
    let touched := fun x => ∃ e ∈ S, G.Inc e x
    have slots : S.biUnion T = univ.filter (fun p : G.TailSlots => touched p.1) := by
      ext p
      simp [touched,T]
    have atVertex (x : V) :
        (∑ e ∈ S, multiplicity x (G.ends e)) ≤
          2 * (∑ _ : Fin (G.degree x / 2), if touched x then 1 else 0) := by
      by_cases hit : touched x
      · simp only [if_pos hit,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
        rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (h x))]
        exact sum_le_sum_of_subset (subset_univ _)
      simp only [if_neg hit,sum_const_zero,mul_zero,nonpos_iff_eq_zero]
      refine sum_eq_zero fun e m => ?_
      have no : x ∉ G.ends e := fun a => hit ⟨e,m,a⟩
      generalize G.ends e = p at no ⊢
      induction p using Sym2.inductionOn with
      | _ a b =>
        rw [Sym2.mem_iff,not_or] at no
        simp [multiplicity,Ne.symm no.1,Ne.symm no.2]
    have le := sum_le_sum (s := univ) fun x _ => atVertex x
    rw [sum_comm,← mul_sum] at le
    simp only [multiplicity_sum] at le
    rw [sum_const,smul_eq_mul] at le
    rw [slots,card_filter,Fintype.sum_sigma]
    rw [mul_comm #S 2] at le
    exact Nat.le_of_mul_le_mul_left le (by decide : 0 < 2)
  obtain ⟨f,inj,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,G.tail_slots_count h⟩), fun e => (mem_filter.mp (m e)).2⟩

theorem even_iff_balanced_orientation :
    G.EvenGraph ↔ ∃ D : DGraph V E, G.IsOrientation D ∧ D.Balanced := by
  constructor
  · intro even
    obtain ⟨f,inc⟩ := G.tail_assignment even
    let D : DGraph V E := ⟨G.vertices,fun e => ((f e).1,Sym2.Mem.other (inc e))⟩
    have oriented : D.underlying = G := by
      apply UGraph.ext
      funext e
      exact Sym2.other_spec (inc e)
    refine ⟨D,oriented,?_⟩
    intro x
    have out : D.outDegree x = G.degree x / 2 := by
      unfold DGraph.outDegree
      rw [Fintype.sum_equiv f (fun e => if D.tail e = x then 1 else 0) (fun p => if p.1 = x then 1 else 0) (fun _ => rfl),
        Fintype.sum_sigma]
      rw [sum_eq_single_of_mem x (mem_univ _)]
      · simp
      · intro y _ ne
        simp [ne]
    have eq := D.underlying_degree x
    rw [oriented,DGraph.degree] at eq
    have parity := even x
    obtain ⟨k,hk⟩ := parity
    unfold DGraph.BalancedAt
    omega
  · rintro ⟨D,rfl',bal⟩ x
    rw [← (show D.underlying = G from rfl'),D.underlying_degree,DGraph.degree,bal x]
    exact ⟨_,rfl⟩

end Xu.UGraph
