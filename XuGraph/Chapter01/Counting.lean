import XuGraph.Chapter01.Graphs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open Finset
open Fintype (card card_le_of_injective)
namespace Xu

variable {V E : Type*} [Fintype V] [DecidableEq V]

abbrev ArcSlot (V : Type*) [Fintype V] [DecidableEq V] :=
  ↥(univ : Finset V).offDiag

abbrev EdgeSlot (V : Type*) := {p : Sym2 V // ¬p.IsDiag}

theorem arc_slots : card (ArcSlot V) = card V * (card V - 1) := by
  simp only [ArcSlot, Fintype.card_coe, offDiag_card, card_univ, Nat.mul_sub, Nat.mul_one]

theorem edge_slots : card (EdgeSlot V) = card V * (card V - 1) / 2 := by
  rw [← Nat.choose_two_right]
  exact Sym2.card_subtype_not_diag

theorem DGraph.size_bound [Fintype E] (D : DGraph V E) (h : D.Simple) :
    D.size ≤ D.order * (D.order - 1) := by
  let f : E → ArcSlot V := fun e => ⟨D.ends e, mem_offDiag.mpr
    ⟨mem_univ _, mem_univ _, h.1 e⟩⟩
  rw [DGraph.order, ← arc_slots]
  exact card_le_of_injective f fun _ _ he => h.2 (congrArg Subtype.val he)

theorem UGraph.size_bound [Fintype E] (G : UGraph V E) (h : G.Simple) :
    G.size ≤ G.order * (G.order - 1) / 2 := by
  let f : E → EdgeSlot V := fun e => ⟨G.ends e, h.1 e⟩
  rw [UGraph.order, ← edge_slots]
  exact card_le_of_injective f fun _ _ he => h.2 (congrArg Subtype.val he)

theorem labelled_counts :
    card (Finset (ArcSlot V)) = 2 ^ (card V * (card V - 1)) ∧
    card (Finset (EdgeSlot V)) = 2 ^ (card V * (card V - 1) / 2) := by
  simp only [Fintype.card_finset, arc_slots, edge_slots, and_self]

theorem labelled_fixed_counts (m : ℕ) :
    card {s : Finset (ArcSlot V) // s.card = m} = (card V * (card V - 1)).choose m ∧
    card {s : Finset (EdgeSlot V) // s.card = m} = (card V * (card V - 1) / 2).choose m := by
  simp only [Fintype.card_finset_len, arc_slots, edge_slots, and_self]

section
omit [Fintype V] [DecidableEq V]

noncomputable def UGraph.orient (G : UGraph V E) (b : E → Bool) : DGraph V E :=
  ⟨G.vertices, fun e => G.symmetric.ends (e, b e)⟩

theorem UGraph.orient_valid (G : UGraph V E) (b : E → Bool) : G.IsOrientation (G.orient b) := by
  exact UGraph.ext (funext fun e => G.symmetric_ends e (b e))

theorem UGraph.orient_injective (G : UGraph V E) (hl : ∀ e, ¬G.Loop e) :
    Function.Injective G.orient := by
  intro b c h
  funext e
  have ne : (G.ends e).out.1 ≠ (G.ends e).out.2 := by
    intro eq
    apply hl e
    unfold Loop
    conv => arg 1; rw [← (G.ends e).out_eq]
    exact eq
  have same := congrArg (fun D : DGraph V E => D.ends e) h
  change (if b e then (G.ends e).out.swap else (G.ends e).out) =
    (if c e then (G.ends e).out.swap else (G.ends e).out) at same
  cases hb : b e <;> cases hc : c e <;> simp [hb, hc, Prod.ext_iff, ne] at same ⊢

theorem UGraph.orientations [Fintype E] (G : UGraph V E) (hl : ∀ e, ¬G.Loop e) :
    Nat.card {D // G.IsOrientation D} = 2 ^ G.size := by
  let f : (E → Bool) → {D // G.IsOrientation D} := fun b => ⟨G.orient b, G.orient_valid b⟩
  have inj : Function.Injective f :=
    fun _ _ h => G.orient_injective hl (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    rintro ⟨D, hD⟩
    have opt (e : E) : ∃ b, G.symmetric.ends (e, b) = D.ends e := by
      have eq : s((G.ends e).out.1, (G.ends e).out.2) = s((D.ends e).1, (D.ends e).2) :=
        (G.ends e).out_eq.trans (congrArg (fun H : UGraph V E => H.ends e) hD.symm)
      rcases Sym2.eq_iff.mp eq with h | h
      · exact ⟨false, Prod.ext h.1 h.2⟩
      · exact ⟨true, Prod.ext h.2 h.1⟩
    choose b hb using opt
    refine ⟨b, Subtype.ext ?_⟩
    change G.orient b = D
    exact DGraph.ext (funext hb)
  classical
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]
  rfl

end

open SimpleGraph

omit [DecidableEq V] in

theorem turan_extremal (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 0 < k) (h : G.CliqueFree (k + 1)) :
    #G.edgeFinset ≤ #(turanGraph (card V) k).edgeFinset ∧
      (#G.edgeFinset = #(turanGraph (card V) k).edgeFinset ↔
       Nonempty (G ≃g turanGraph (card V) k)) := by
  have bound (H : SimpleGraph V) [DecidableRel H.Adj] (hc : H.CliqueFree (k + 1)) :
      #H.edgeFinset ≤ #(turanGraph (card V) k).edgeFinset := by
    rw [card_edgeFinset_turanGraph]
    exact hc.card_edgeFinset_le
  refine ⟨bound G h, fun eq => ?_, fun ⟨i⟩ => i.card_edgeFinset_eq⟩
  apply (isTuranMaximal_iff_nonempty_iso_turanGraph hk).mp
  exact ⟨h, fun H _ hc => (bound H hc).trans_eq eq.symm⟩

end Xu
