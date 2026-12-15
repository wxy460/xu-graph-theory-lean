import XuGraph.Chapter07.GrayGridTable

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {I J : Type} {v₀ : I → V} {w₀ : J → W}

abbrev Row (p : K →* Equiv.Perm V) (x : V) := {y // ∃ g, p g x = y}

theorem row_stabilizer [Finite K] [Finite V] (p : K →* Equiv.Perm V) (x : V) :
    Nat.card (Row p x) * Nat.card (atVertex p x) = Nat.card K := by
  letI := MulAction.compHom V p
  exact (Nat.card_prod _ _).symm.trans (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup K x))

variable [Finite V] [Finite W]

theorem Paired.stabilizers (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : ¬Loose p x) : Nat.card (atVertex p x) = 3 := by
  obtain ⟨a,i⟩ := h.exists_right x
  let e : atVertex p x → {b // R x b} := fun g =>
    ⟨q g.val a,by
      have t : p g.val x = x := g.property
      simpa only [t] using (d.act g.val _ _).mp i⟩
  have c : Function.Bijective e := by
    constructor
    · intro g k b
      have j : p g.val x = x := g.property
      have z : p k.val x = x := k.property
      exact Subtype.ext (d.flag_inj h o i (Prod.ext (j.trans z.symm) (congrArg Subtype.val b)))
    rintro ⟨b,k⟩
    obtain ⟨g,m,rfl⟩ := d.leaf_neighbors h o l i k
    exact ⟨⟨g,m⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ c)).trans (h.left x)

theorem Paired.orbit_size [Finite K] (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (x : V) :
    Nat.card (Row p x) = if Loose p x then Nat.card K else Nat.card K / 3 := by
  by_cases i : Loose p x
  · rw [if_pos i]
    have e : K ≃ Row p x := Equiv.ofBijective (fun g => ⟨p g x,g,rfl⟩)
      ⟨fun _ _ k => i (congrArg Subtype.val k),by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩⟩
    exact Nat.card_congr e.symm
  rw [if_neg i]
  have t := row_stabilizer p x
  rw [d.stabilizers h o i] at t
  omega

theorem Paired.tip_unique (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (t : Trunks p v₀) {i j : I} {g : K} (u : R (v₀ i) a) (v : R (v₀ j) b)
    (k : ¬Loose q b) (w : q g a = b) : i = j ∧ a = b := by
  have e : R (p g (v₀ i)) b := by simpa only [w] using (d.act g _ _).mp u
  obtain ⟨r,f,m⟩ := d.turn.leaf_neighbors h.turn o (x := b) (a := p g (v₀ i))
    (b := v₀ j) k e v
  have z : p (r*g) (v₀ i) = p 1 (v₀ j) := by simpa using m
  obtain ⟨l,y⟩ := t.unique z
  exact ⟨l,by simpa [map_mul,w,f] using (congrArg (fun s => q s a) y).symm⟩

end Flags.Cubic

end
end Xu
