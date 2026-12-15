import XuGraph.Chapter07.GrayTrunks

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {I J : Type} {v₀ : I → V} {w₀ : J → W}

abbrev Tip (R : V → W → Prop) (q : K →* Equiv.Perm W) (x : V) :=
  {y // R x y ∧ ¬Loose q y}

theorem Board.slots [Finite W] [Finite K] [Fintype J] (h : Board R)
    (u : Trunks q w₀) (x : V) :
    (∑ j, weight R q x (w₀ j)) + Nat.card (Tip R q x) = 3 := by
  have c : Nat.card {a : Subtype (Loose q) // R x a.val} + Nat.card (Tip R q x) = 3 := by
    let e := Equiv.sumCompl (fun a : {y // R x y} => Loose q a.val)
    let m : {a : Subtype (Loose q) // R x a.val} ≃ {a : {y // R x y} // Loose q a.val} :=
      ⟨fun a => ⟨⟨_,a.property⟩,a.val.property⟩,fun a => ⟨⟨_,a.property⟩,a.val.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    let t := Equiv.subtypeSubtypeEquivSubtypeInter (R x) (fun y => ¬Loose q y)
    rw [Nat.card_congr m,← Nat.card_congr t,← Nat.card_sum,Nat.card_congr e,h.left]
  let m := (Equiv.subtypeProdEquivSigmaSubtype (fun j k => R x (q k (w₀ j)))).symm.trans
    (Equiv.subtypeEquivOfSubtype (p := fun a : Subtype (Loose q) => R x a.val) u.equiv)
  rw [← Nat.card_congr m,Nat.card_sigma] at c
  change (∑ j, weight R q x (w₀ j)) + Nat.card (Tip R q x) = 3 at c
  exact c

theorem Trunks.card [Finite I] [Finite K] (u : Trunks p v₀) :
    Nat.card (Subtype (Loose p)) = Nat.card I * Nat.card K :=
  (Nat.card_congr u.equiv.symm).trans (Nat.card_prod _ _)

theorem Paired.tip_count [Finite V] [Finite W] [Finite K] [Fintype I]
    (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K)) (s : Nat.card K < Nat.card V)
    (l : Trunks p v₀) :
    (∑ i, Nat.card (Tip R q (v₀ i))) * Nat.card K = Nat.card {y // ¬Loose q y} * 3 := by
  let M := (Σ i, Tip R q (v₀ i)) × K
  let N := Σ y : {a // ¬Loose q a}, {t // R t y.val}
  let f : M → N := fun z => ⟨⟨q z.2 z.1.2.val,by rw [loose_move];exact z.1.2.property.2⟩,
    ⟨p z.2 (v₀ z.1.1),(d.act _ _ _).mp z.1.2.property.1⟩⟩
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i,⟨a,k⟩⟩,g⟩ ⟨⟨j,⟨y,r⟩⟩,t⟩ e
      have m : p g (v₀ i) = p t (v₀ j) := congrArg (fun z : N => z.2.val) e
      obtain ⟨rfl,rfl⟩ := l.unique m
      have u : q g a = q g y := congrArg (fun z : N => z.1.val) e
      cases (q g).injective u
      rfl
    rintro ⟨⟨a,k⟩,⟨x,j⟩⟩
    obtain ⟨i,g,rfl⟩ := (l.all _).mp (d.leaf_parent h o s j k)
    refine ⟨(⟨i,⟨q g⁻¹ a,?_,by rwa [loose_move]⟩⟩,g),?_⟩
    · simpa using (d.act g⁻¹ _ _).mp j
    have ext (u v : N) (a : u.1.val = v.1.val) (b : u.2.val = v.2.val) : u = v := by
      rcases u with ⟨⟨_,_⟩,⟨_,_⟩⟩
      rcases v with ⟨⟨_,_⟩,⟨_,_⟩⟩
      dsimp at a b
      cases a
      cases b
      rfl
    exact ext _ _ (by simp [f]) rfl
  letI := Fintype.ofFinite {y // ¬Loose q y}
  have t := Nat.card_congr (Equiv.ofBijective _ b)
  unfold M N at t
  rw [Nat.card_prod,Nat.card_sigma,Nat.card_sigma] at t
  simpa [h.right,← Nat.card_eq_fintype_card] using t

theorem Paired.core_count [Finite V] [Finite W] [Finite K] [Fintype I] [Fintype J]
    (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K)) (s : Nat.card K < Nat.card V)
    (l : Trunks p v₀) (r : Trunks q w₀) :
    (∑ i, ∑ j, weight R q (v₀ i) (w₀ j)) * Nat.card K + 3 * Nat.card V =
    3 * (Nat.card I + Nat.card J) * Nat.card K := by
  have a := d.tip_count h o s l
  have b : (∑ i, ∑ j, weight R q (v₀ i) (w₀ j)) + (∑ i, Nat.card (Tip R q (v₀ i))) =
      Nat.card I * 3 := by
    rw [← Finset.sum_add_distrib]
    simp [h.slots r,← Nat.card_eq_fintype_card]
  have c := Nat.card_congr (Equiv.sumCompl (Loose q))
  rw [Nat.card_sum,r.card,← h.equal] at c
  have d' := congrArg (· * Nat.card K) b
  dsimp only at d'
  rw [Nat.add_mul,a] at d'
  rw [← c]
  linarith only [d']

theorem weight_pos [Finite K] :
    0 < weight R q x a ↔ ∃ g, R x (q g a) := by
  rw [weight,Nat.card_pos_iff,and_iff_left (by infer_instance),nonempty_subtype]

end Flags.Cubic

end
end Xu
