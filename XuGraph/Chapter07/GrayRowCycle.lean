import XuGraph.Chapter07.GrayNormalOrbit

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

open Subgroup MulAction

structure Spins (x y : K) : Prop where
  generates : ∀ H : Subgroup K, x ∈ H → y ∈ H → ∀ z, z ∈ H
  cycle : ∃ σ : MulAut K, σ x = x⁻¹*y ∧ σ y = x⁻¹

def Stencil (R : V → W → Prop) (q : K →* Equiv.Perm W) (x : V) (a : W) (g t : K) :=
  ∀ z, R x (q z a) ↔ z = 1 ∨ z = g ∨ z = t

theorem Paired.generators [Finite V] [Finite W] (d : Paired R p q) (h : Board R)
    (i : FreeOn p) (j : FreeOn q) (s : Nat.card K = Nat.card V)
    (x : V) (a : W) {g t : K} (m : Stencil R q x a g t)
    (H : Subgroup K) (f : g ∈ H) (l : t ∈ H) (z : K) : z ∈ H := by
  let u := regularMap i s x
  let v := regularMap j (s.trans h.equal) a
  have w := h.linked (fun y => u.symm y ∈ H) (fun b => v.symm b ∈ H) (by
    intro y b e
    obtain ⟨b₁,rfl⟩ := u.surjective y
    obtain ⟨b₂,rfl⟩ := v.surjective b
    simp only [u.symm_apply_apply,v.symm_apply_apply]
    have r : b₁⁻¹*b₂ ∈ H := by
      rcases (m _).mp ((d.shift b₁ b₂ x a).mp e) with c|c|c
      · rw [c];exact H.one_mem
      · rw [c];exact f
      rw [c];exact l
    exact ⟨fun a => by simpa using H.mul_mem a r,fun a => by simpa using H.mul_mem a (H.inv_mem r)⟩)
  simpa only [Equiv.symm_apply_apply] using (w (u z) (v 1)).mpr
    (by simpa only [v.symm_apply_apply] using H.one_mem)

theorem Active.triple [Finite K] (d : Active R p q) (h : Board R) (x : V) :
    ∃ g : K, p g x = x ∧ g ≠ 1 ∧ g^3 = 1 := by
  let U := atVertex p x
  letI := d.toPaired.onNeighbors x
  letI : IsPretransitive U {y // R x y} := by
    constructor
    intro a b
    obtain ⟨g,i,j⟩ := d.trans x a.val x b.val a.property b.property
    exact ⟨⟨g,i⟩,Subtype.ext j⟩
  have m : 3 ∣ Nat.card U := by
    obtain ⟨a,j⟩ := h.exists_right x
    let y : {y // R x y} := ⟨a,j⟩
    letI := Fintype.ofFinite U
    haveI : Finite {y // R x y} := (Nat.card_pos_iff.mp (by rw [h.left];decide)).2
    letI := Fintype.ofFinite {y // R x y}
    have t := card_orbit_mul_card_stabilizer_eq_card_group U y
    simp only [← Nat.card_eq_fintype_card,orbit_eq_univ,Nat.card_univ,h.left] at t
    exact ⟨_,t.symm⟩
  obtain ⟨g,e⟩ := exists_prime_orderOf_dvd_card' 3 m
  exact ⟨g.val,g.property,fun u => absurd ((orderOf_eq_one_iff.mpr
    (show g = 1 from Subtype.ext u)).symm.trans e) (by decide),
    congrArg U.subtype (show g^3 = 1 by rw [← e,pow_orderOf_eq_one])⟩

theorem Paired.stencil [Finite V] [Finite W] (d : Paired R p q) (h : Board R)
    (j : R x a) {g : K} (f : p g x = x) (l : g ≠ 1) (m : g^3 = 1)
    {A : Type} [Group A] {v : A →* Equiv.Perm W} (i : FreeOn v)
    {b c : A} (k : q g a = v b a) (r : q g (q g a) = v c a) :
    Stencil R v x a b c := by
  have e (y : W) (w : R x y) : R x (q g y) := by simpa only [f] using (d.act g _ _).mp w
  have n (y : W) (w : R x y) : q g y ≠ y :=
    fun z => l (d.fixed h m (by decide) w f z)
  intro z
  constructor
  · intro a1
    rcases free_three (h.left x) e n (by decide : Odd 3)
      (by rw [← map_pow,m,map_one]) j a1 with t|t|t
    · exact .inl (i a (by simpa using t : v z a = v 1 a))
    · exact .inr (.inl (i a (t.trans k)))
    exact .inr (.inr (i a (t.trans r)))
  rintro (rfl|rfl|rfl)
  · simpa
  · rw [← k];exact e _ j
  rw [← r];exact e _ (e _ j)

theorem Active.spins [Finite V] [Finite W] [Finite K] (d : Active R p q) (h : Board R)
    {U : Subgroup K} (s : IsPGroup 2 U) (r : U.Normal) (b : Nat.card U = Nat.card V)
    (j : R x a) :
    ∃ m t : U, Stencil R (q.comp U.subtype) x a m t ∧ Spins m t := by
  letI := r
  let v := q.comp U.subtype
  have f := d.normal_free h s r
  have i := d.turn.normal_free h.turn s r
  obtain ⟨g,k,l,z⟩ := d.triple h x
  let e := regularMap i (b.trans h.equal) a
  obtain ⟨m,w⟩ := e.surjective (q g a)
  obtain ⟨t,y⟩ := e.surjective (q g (q g a))
  change v m a = _ at w
  change v t a = _ at y
  have c := d.toPaired.stencil h j k l z i w.symm y.symm
  refine ⟨m,t,c,(d.toPaired.sub U).generators h f i b x a c,?_⟩
  let u : MulAut U := MulAut.conjNormal g
  have n (a1 : U) : v (u a1 * m) a = q g (v a1 a) := by
    rw [map_mul,Equiv.Perm.mul_apply,w]
    change q (u a1).val (q g a) = q g (q a1.val a)
    unfold u
    rw [MulAut.conjNormal_apply]
    simp
  have p1 : u m * m = t := i a (by
    change v (u m * m) a = v t a
    rw [n,w,y])
  have p2 : u t * m = 1 := i a (by
    change v (u t * m) a = v 1 a
    rw [n,y,map_one]
    have w1 : g*(g*g) = 1 := by simpa [pow_succ',pow_two] using z
    rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← map_mul,← map_mul,mul_assoc,w1,map_one])
  refine ⟨MulAut.conj m⁻¹ * u,?_,?_⟩
  · change m⁻¹ * u m * (m⁻¹)⁻¹ = _
    rw [inv_inv,mul_assoc,p1]
  change m⁻¹ * u t * (m⁻¹)⁻¹ = _
  rw [inv_inv,mul_assoc,p2,mul_one]

theorem Stencil.dual [Finite V] [Finite W] (u : Paired R p q) (h : Board R)
    (l : FreeOn p) (i : FreeOn q) (j : Nat.card K = Nat.card V)
    {g t : K} (w : Stencil R q x a g t) {σ : MulAut K} (m : σ g = g⁻¹) (n : σ t = t⁻¹) :
    Dual R := by
  apply u.regular_dual l i j (j.trans h.equal) x a σ
  intro k
  rw [w,w]
  simp only [inv_eq_iff_eq_inv,inv_one,← m,← n]
  simp

end Flags.Cubic

end
end Xu
