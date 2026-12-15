import XuGraph.Chapter07.GrayTriple

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

theorem Board.from_image (h : Board R) {S : A → A → Prop} (d : Symmetric S)
    [Nonempty A] [Finite A] [Finite V] [Finite W] (s : Nat.card A = Nat.card V)
    (f : A → V) (g : A → W)
    (l : ∀ i y, R (f i) y ↔ ∃ j, S i j ∧ g j = y)
    (r : ∀ j x, R x (g j) ↔ ∃ i, S j i ∧ f i = x) : False := by
  have k := h.linked (fun x => ∃ i, f i = x) (fun y => ∃ j, g j = y) (by
    intro x y a
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,_,m⟩ := (l i y).mp a
      exact ⟨j,m⟩
    rintro ⟨j,rfl⟩
    obtain ⟨i,_,m⟩ := (r j x).mp a
    exact ⟨i,m⟩)
  obtain ⟨a⟩ := ‹Nonempty A›
  let u := Equiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨fun x => (k x (g a)).mpr ⟨a,rfl⟩,s⟩)
  let v := Equiv.ofBijective g ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨fun y => (k (f a) y).mp ⟨a,rfl⟩,s.trans h.equal⟩)
  have e (i j : A) : R (u i) (v j) ↔ S i j := by
    change R (f i) (g j) ↔ _
    rw [l]
    exact ⟨by rintro ⟨z,b,t⟩;exact v.injective t ▸ b,fun b => ⟨j,b,rfl⟩⟩
  apply h.no
  refine ⟨u.symm.trans v,v.symm.trans u,?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := u.surjective x
  obtain ⟨j,rfl⟩ := v.surjective y
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,e]
  exact ⟨fun b => d b,fun b => d b⟩

abbrev Nine := Fin 3 × Fin 3

def ninePoint (p : K →* Equiv.Perm V) (x : V) (c b : K) (i : Nine) :=
  p (c^i.2.val*b^i.1.val) x

def nineEdge (c : K) (i j : Nine) := c^(i.2.val+i.1.val*j.1.val+j.2.val) = 1

theorem nineRow (d : Paired R p q) {g t c : K} (u : Spin R p q x a g)
    (v : Spin (flip R) q p a x t) (w : c ∈ Subgroup.center K)
    (e : t*g = c*(g*t)) (z : c^3 = 1) (i : Nine) (b : W) :
    R (ninePoint p x c t i) b ↔ ∃ j, nineEdge c i j ∧ ninePoint q a c⁻¹ g j = b := by
  let m := c^i.2.val*t^i.1.val
  have f (j : Nine) (s : nineEdge c i j) :
      q m (q (g^j.1.val) a) = ninePoint q a c⁻¹ g j := by
    have r : c^(i.2.val+i.1.val*j.1.val) = (c⁻¹)^j.2.val := by
      rw [inv_pow,← mul_eq_one_iff_eq_inv,← pow_add]
      exact s
    have n : q (t^i.1.val) a = a := by
      rw [map_pow]
      exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self v.fixed _
    rw [← Equiv.Perm.mul_apply,← map_mul]
    unfold m ninePoint
    rw [mul_assoc,central_pair w e,← mul_assoc,← pow_add,r,← mul_assoc,map_mul,
      Equiv.Perm.mul_apply,n]
  constructor
  · intro h
    have r : R x ((q m).symm b) :=
      (d.act m _ _).mpr (by rw [Equiv.apply_symm_apply];exact h)
    obtain ⟨k,l⟩ := (u.row _).mp r
    obtain ⟨s,y⟩ := inverse_cube z (i.2.val+i.1.val*k.val)
    have r : nineEdge c i (k,s) := by
      unfold nineEdge
      dsimp only
      rw [pow_add,y,mul_inv_cancel]
    exact ⟨_,r,(f _ r).symm.trans (by rw [l,Equiv.apply_symm_apply])⟩
  rintro ⟨j,r,rfl⟩
  rw [← f _ r]
  exact (d.act m _ _).mp ((u.row _).mpr ⟨_,rfl⟩)

theorem Board.not_nine [Finite V] [Finite W] (h : Board R) (s : Nat.card V = 9) : False := by
  obtain ⟨U,m⟩ := h.pick (n := 3) Nat.prime_three (by rw [s];decide)
  obtain ⟨x,a,j⟩ := h.occurs
  have d := (paired R).sub U
  have o : Odd (Nat.card U) := by rw [m];decide
  obtain ⟨g,u⟩ := d.spin h o (by rw [s,m];decide) j
  obtain ⟨t,v⟩ := d.turn.spin h.turn o (by rw [← h.equal,s,m];decide) (x := a) (a := x) j
  obtain ⟨c,w,z,e⟩ := central_step m g t
  have k : Symmetric (nineEdge c) := by
    intro i j
    unfold nineEdge
    rw [Nat.mul_comm j.1.val,show j.2.val+i.1.val*j.1.val+i.2.val =
      i.2.val+i.1.val*j.1.val+j.2.val by omega]
    exact fun r => r
  refine h.from_image k (by rw [s,Nat.card_prod];simp) _ _ (nineRow d u v w e z) ?_
  have i : g*t = c⁻¹*(t*g) := by rw [e,inv_mul_cancel_left]
  have r := nineRow d.turn v u ((Subgroup.center _).inv_mem w) i (by rw [inv_pow,z,inv_one])
  simpa only [inv_inv,show nineEdge c⁻¹ = nineEdge c from
    funext fun _ => funext fun _ => propext (by simp [nineEdge]),flip] using r

theorem Board.not_three [Finite V] [Finite W] (h : Board R) (s : Nat.card V = 3) : False := by
  have all (x : V) (y : W) : R x y := by
    have e := (Nat.bijective_iff_injective_and_card (Subtype.val (p := fun x => R x y))).mpr
      ⟨Subtype.val_injective,(h.right y).trans s.symm⟩
    obtain ⟨⟨a,r⟩,rfl⟩ := e.2 x
    exact r
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  let e := Fintype.equivOfCardEq (α := V) (β := W)
    (by simpa only [Nat.card_eq_fintype_card] using h.equal)
  exact h.no ⟨e,e.symm,fun x y => iff_of_true (all _ _) (all _ _)⟩

end Flags.Cubic

end
end Xu
