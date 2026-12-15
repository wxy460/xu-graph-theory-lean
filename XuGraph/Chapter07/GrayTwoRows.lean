import XuGraph.Chapter07.GrayOrbitRows

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

theorem translate_single [Finite K] (P Q : K → Prop)
    (e : Nat.card (Subtype P) = Nat.card (Subtype Q)) (i : Nat.card (Subtype P) ≤ 1) :
    ∃ c, ∀ g, P g ↔ Q (g*c) := by
  by_cases w : Nonempty (Subtype P)
  · have r : Nat.card (Subtype P) = 1 := le_antisymm i (Nat.card_pos (α := Subtype P))
    obtain ⟨k,⟨⟨x,u⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp r
    obtain ⟨l,⟨⟨y,v⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp (e.symm.trans r)
    refine ⟨x⁻¹*y,fun g => ⟨fun z => ?_,fun z => ?_⟩⟩
    · have b : g = x := congrArg Subtype.val (k.elim ⟨g,z⟩ ⟨x,u⟩)
      simpa [b] using v
    have b : g*(x⁻¹*y) = y := congrArg Subtype.val (l.elim ⟨_,z⟩ ⟨_,v⟩)
    have t : g = x := mul_right_cancel (b.trans (mul_inv_cancel_left x y).symm)
    exact t.symm ▸ u
  refine ⟨1,fun g => iff_of_false (fun a => w ⟨⟨g,a⟩⟩) ?_⟩
  intro a
  have m : 0 < Nat.card (Subtype Q) := Nat.card_pos_iff.mpr ⟨⟨⟨_,a⟩⟩,inferInstance⟩
  exact w (Nat.card_pos_iff.mp (e.symm ▸ m : 0 < Nat.card (Subtype P))).1

theorem thin_corner [Finite K] (h : Board R) (d : Paired R p q)
    {v : Fin 2 → V} {w : Fin 2 → W} (i : Chart p v) (j : Chart q w)
    (l : weight R q (v 0) (w 1) ≤ 1) :
    ∃ c, ∀ g, R (v 0) (q g (w 1)) ↔ R (v 1) (q (g*c) (w 0)) := by
  have a := h.total (v 0) j
  have b := h.turn.total (w 0) i
  rw [Fin.sum_univ_two] at a
  rw [Fin.sum_univ_two,← d.symm_weight,← d.symm_weight] at b
  exact translate_single _ _ (Nat.add_left_cancel (a.trans b.symm)) l

theorem Paired.two_dual {I : Type} [CommGroup I]
    {u : I →* Equiv.Perm V} {t : I →* Equiv.Perm W} (d : Paired R u t)
    {v : Fin 2 → V} {w : Fin 2 → W} (i : Chart u v) (j : Chart t w)
    (c : I) (l : ∀ g, R (v 0) (t g (w 1)) ↔ R (v 1) (t (g*c) (w 0))) : Dual R := by
  let m : Fin 2 → I := fun r => if r = 0 then c else 1
  let e := Equiv.prodShear (Equiv.refl (Fin 2))
    (fun r => (Equiv.inv I).trans (Equiv.mulRight (m r)))
  refine ⟨i.equiv.symm.trans (e.trans j.equiv),j.equiv.symm.trans (e.trans i.equiv),?_⟩
  intro x a
  obtain ⟨⟨r,g⟩,rfl⟩ := i.equiv.surjective x
  obtain ⟨⟨s,k⟩,rfl⟩ := j.equiv.surjective a
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  change R (u g (v r)) (t k (w s)) ↔ R (u (k⁻¹*m s) (v s)) (t (g⁻¹*m r) (w r))
  rw [d.shift,d.shift,mul_inv_rev,inv_inv]
  have z : (m s)⁻¹*k*(g⁻¹*m r) = g⁻¹*k*((m s)⁻¹*m r) := by ac_rfl
  rw [z]
  fin_cases r <;> fin_cases s <;> simp [m]
  · simpa using l (g⁻¹*k)
  simpa [mul_assoc] using (l (g⁻¹*k*c⁻¹)).symm

theorem Board.not_two {I : Type} [CommGroup I] [Finite I] [Finite V] [Finite W]
    {u : I →* Equiv.Perm V} {t : I →* Equiv.Perm W} (h : Board R)
    (d : Paired R u t) (f : FreeOn u) (g : FreeOn t) (s : Nat.card V = 2 * Nat.card I) : False := by
  obtain ⟨v,i⟩ := f.chart s
  obtain ⟨w,j⟩ := g.chart (h.equal.symm.trans s)
  have a := h.total (v 0) j
  rw [Fin.sum_univ_two] at a
  apply h.no
  by_cases l : weight R t (v 0) (w 1) ≤ 1
  · obtain ⟨c,k⟩ := thin_corner h d i j l
    exact d.two_dual i j c k
  have b : weight R t (v 0) ((w ∘ Equiv.swap (0 : Fin 2) 1) 1) ≤ 1 := by simp;omega
  obtain ⟨c,k⟩ := thin_corner h d i (j.relabel _) b
  exact d.two_dual i (j.relabel _) c k

theorem Board.not_twice_prime [Finite V] [Finite W] (h : Board R) (hp : Nat.Prime m)
    (b : 3 < m) (s : Nat.card V = 2*m) : False := by
  haveI : Fact m.Prime := ⟨hp⟩
  obtain ⟨U,c⟩ := h.pick (n := 1) hp (by rw [s,pow_one];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rw [pow_one] at c
  haveI := isCyclic_of_prime_card c
  letI := IsCyclic.commGroup (α := U)
  have d := (paired R).sub U
  have o : Odd (Nat.card U) := by rw [c];exact hp.odd_of_ne_two (by omega)
  have w : Nat.Coprime (Nat.card U) 3 := by
    rw [c];exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) b)
  exact h.not_two d (d.free h o w) (d.turn.free h.turn o w) (by rw [c,s])

end Flags.Cubic

end
end Xu
