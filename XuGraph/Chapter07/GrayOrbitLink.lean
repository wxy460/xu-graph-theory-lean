import XuGraph.Chapter07.GraySlots

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {I J : Type} {v₀ : I → V} {w₀ : J → W}

def Carried (p : K →* Equiv.Perm V) (v : I → V) (f : I → Prop) (x : V) :=
  ∃ i g, p g (v i) = x ∧ f i

theorem Trunks.carried (u : Trunks p v₀) (f : I → Prop) (i : I) (g : K) :
    Carried p v₀ f (p g (v₀ i)) ↔ f i := by
  refine ⟨?_,fun r => ⟨i,g,rfl,r⟩⟩
  rintro ⟨j,k,e,r⟩
  exact (u.unique e).1 ▸ r

theorem Carried.move {f : I → Prop} (w : Carried p v₀ f x) (g : K) :
    Carried p v₀ f (p g x) := by
  obtain ⟨i,t,rfl,j⟩ := w
  exact ⟨i,g*t,by simp,j⟩

def Broaden (R : V → W → Prop) (p : K →* Equiv.Perm V) (P : V → Prop) (Q : W → Prop) (x : V) :=
  if Loose p x then P x else ∃ y, R x y ∧ Q y

variable [Finite V] [Finite W] [Finite K]

omit [Finite K] in
theorem Paired.broaden (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    {P : V → Prop} {Q : W → Prop} (w : ∀ g a, Q a → Q (q g a)) (j : R x a) (l : ¬ Loose p x) :
    Broaden R p P Q x ↔ Q a := by
  rw [Broaden,if_neg l]
  refine ⟨?_,fun k => ⟨a,j,k⟩⟩
  rintro ⟨b,k,m⟩
  obtain ⟨g,_,rfl⟩ := d.leaf_neighbors h o l k j
  exact w g b m

theorem Paired.trunk_link (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (s : Nat.card K < Nat.card V) (l : Trunks p v₀) (r : Trunks q w₀)
    (f : I → Prop) (g : J → Prop)
    (t : ∀ i j, 0 < weight R q (v₀ i) (w₀ j) → (f i ↔ g j)) :
    ∀ i j, f i ↔ g j := by
  let P := Carried p v₀ f
  let Q := Carried q w₀ g
  let A := Broaden R p P Q
  let B := Broaden (flip R) q Q P
  have step (x y) (a : R x y) : A x ↔ B y := by
    by_cases i : Loose p x
    · rw [show A x = P x from if_pos i]
      by_cases j : Loose q y
      · rw [show B y = Q y from if_pos j]
        obtain ⟨u,b,rfl⟩ := (l.all _).mp i
        obtain ⟨v,c,rfl⟩ := (r.all _).mp j
        rw [show P _ ↔ _ from l.carried f u b,show Q _ ↔ _ from r.carried g v c]
        exact t u v (weight_pos.mpr ⟨_,(d.shift _ _ _ _).mp a⟩)
      exact (d.turn.broaden h.turn o (P := Q) (Q := P) (x := y) (a := x)
        (fun k _ z => z.move k) a j).symm
    have j := d.turn.leaf_parent h.turn o (h.equal ▸ s) (x := y) (a := x) a i
    rw [show B y = Q y from if_pos j]
    exact d.broaden h o (fun k _ z => z.move k) a i
  intro i j
  have c := h.linked A B step (v₀ i) (w₀ j)
  rw [show A _ = P (v₀ i) from if_pos (l.loose i),show B _ = Q (w₀ j) from if_pos (r.loose j)] at c
  simpa [P,Q] using ((l.carried f i 1).symm.trans
    ((show Carried p v₀ f (p 1 (v₀ i)) ↔ Carried q w₀ g (q 1 (w₀ j))
      from by simpa [P,Q] using c).trans (r.carried g j 1)))

theorem Paired.next_loose (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (s : Nat.card K < Nat.card V) (x : V) : ∃ a, R x a ∧ Loose q a := by
  by_contra! u
  let f (z : V) := ∃ g, p g x = z
  let j (b : W) := ∃ z, R z b ∧ f z
  have step (y b) (i : R y b) : f y ↔ j b := by
    refine ⟨fun k => ⟨_,i,k⟩,?_⟩
    rintro ⟨_,r,g,rfl⟩
    have l : ¬Loose q b := by
      have e : R x (q g⁻¹ b) := by simpa using (d.act g⁻¹ _ _).mp r
      simpa only [loose_move] using u _ e
    obtain ⟨k,_,rfl⟩ := d.turn.leaf_neighbors h.turn o (x := b) (a := p g x) (b := y) l r i
    exact ⟨k*g,by simp⟩
  obtain ⟨a,i⟩ := h.exists_right x
  exact s.not_ge (Nat.card_le_card_of_surjective (fun g => p g x)
    (fun y => (h.linked f j step y a).mpr ⟨x,i,1,by simp⟩))

theorem Paired.next_row (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (s : Nat.card K < Nat.card V) (r : Trunks q w₀) (x : V) :
    ∃ j, 0 < weight R q x (w₀ j) := by
  obtain ⟨a,k,u⟩ := d.next_loose h o s x
  obtain ⟨j,g,rfl⟩ := (r.all _).mp u
  exact ⟨j,weight_pos.mpr ⟨g,k⟩⟩

end Flags.Cubic

end
end Xu
