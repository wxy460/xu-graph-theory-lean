import XuGraph.Chapter07.GrayLiftPrime
import XuGraph.Chapter07.GrayLiftSides

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}


theorem orbit_colors (h : CubicPair F) (a : F x y) {u v : V} (b : F u v) :
    PointSimilar F x u ↔ ¬PointSimilar F x v := by
  obtain ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h.move a b
  · have l : PointSimilar F x (g.val x) := ⟨g,rfl⟩
    have m : ¬PointSimilar F x (g.val y) := fun t => h.apart a (t.trans (PointSimilar.symm ⟨g,rfl⟩))
    simp [l,m]
  have l : PointSimilar F x (g.val x) := ⟨g,rfl⟩
  have m : ¬PointSimilar F x (g.val y) := fun t => h.apart a (t.trans (PointSimilar.symm ⟨g,rfl⟩))
  simp [l,m]

theorem Projection.count [Finite V] [Finite W] (h : Projection F S π)
    (free : ∀ x, Function.Injective (fun g : above F π => g.val.val x)) :
    Nat.card V = Nat.card W * Nat.card (above F π) := by
  letI := Fintype.ofFinite W
  have i (w : W) : Nat.card {v // π v = w} = Nat.card (above F π) := by
    obtain ⟨x,rfl⟩ := h.onto w
    let f : above F π → {v // π v = π x} := fun g => ⟨g.val.val x,g.property x⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ e => free x (congrArg Subtype.val e),?_⟩)).symm
    rintro ⟨y,e⟩
    obtain ⟨g,rfl⟩ := h.same x y e.symm
    exact ⟨g,rfl⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π),Nat.card_sigma]
  simp [i]

theorem Projection.index [Finite V] [Finite W] [hp : Fact p.Prime] (big : 3 < p)
    (pc : ¬p ∣ Nat.card W) (a : ∀ x, Nat.card {z // F x z} = 3)
    (r : ∀ x y, ReflTransGen F x y) (h : Projection F S π)
    (free : ∀ x, Function.Injective (fun g : above F π => g.val.val x))
    (t : PointTransitive F) (x : V) : ¬p ∣ (above F π).index := by
  let D := above F π
  let A := atVertex (relGroup F).subtype x
  have c : D.index = Nat.card W * Nat.card A := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := D))
    rw [D.index_mul_card,← transitive_size t x,h.count free]
    exact mul_right_comm _ _ _
  rw [c]
  exact fun e => (hp.out.dvd_mul.mp e).elim pc (stabilizer_prime big a r x)

theorem Projection.obstruction [Finite V] [Finite W] [Fact p.Prime] (big : 3 < p)
    (pc : ¬p ∣ Nat.card W) (a : ∀ x, Nat.card {z // F x z} = 3)
    (r : ∀ x y, ReflTransGen F x y) (h : Projection F S π)
    (free : ∀ x, Function.Injective (fun g : above F π => g.val.val x))
    (g : IsPGroup p (above F π)) (b : CubicPair S) (e : F x y) : ¬PointTransitive F := by
  intro t
  let c := PointSimilar S (π x)
  let N := preserve F (c ∘ π)
  haveI n : N.Normal := preserve_normal r (fun _ _ j => orbit_colors b (h.edge e) (h.edge j))
  let P := g.toSylow (h.index big pc a r free t x)
  have i : P.toSubgroup ≤ N := above_le F π c
  have j : Subgroup.normalizer (above F π : Set (relGroup F)) ≤ N := by
    intro f w z
    have q := h.down w z
    exact ⟨fun k => PointSimilar.trans k q.symm,fun k => PointSimilar.trans k q⟩
  have u : N = ⊤ := (sup_eq_right.mpr j).symm.trans (P.normalizer_sup_eq_top' i)
  obtain ⟨f,k⟩ := t x y
  have v : f ∈ N := by rw [u];trivial
  have d : PointSimilar S (π x) (π (f.val x)) := (v x).mpr (PointSimilar.refl _)
  rw [k] at d
  exact b.apart (h.edge e) d

end Flags.Cubic

end
end Xu
