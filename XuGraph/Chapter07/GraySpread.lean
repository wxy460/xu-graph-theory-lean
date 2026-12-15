import XuGraph.Chapter07.GrayMotion

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

theorem within_three [Finite W] {p : W → Prop} (s : Nat.card {y // p y} = 3)
    {a b c : W} (i : p a) (j : p b) (k : p c) (l : a ≠ b) (m : a ≠ c) (n : b ≠ c)
    {d : W} (w : p d) : d = a ∨ d = b ∨ d = c := by
  letI := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at s
  have u : ({a,b,c} : Finset W) = ({x | p x} : Finset W) := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,i,j,k]
    rw [s]
    simp [l,m,n]
  simpa only [← u,mem_insert,mem_singleton] using (show d ∈ ({x | p x} : Finset W) from mem_filter.mpr ⟨mem_univ _,w⟩)

theorem fixed_odd {f : Equiv.Perm W} (e : f ^ n = 1) (o : Odd n)
    (w : f (f b) = b) : f b = b := by
  obtain ⟨k,rfl⟩ := o
  have h : (f ^ 2) b = b := by rw [pow_two];exact w
  rw [pow_succ',pow_mul] at e
  have c := congrArg (fun t : Equiv.Perm W => t b) e
  simpa [Equiv.Perm.mul_apply,Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h k] using c

theorem holds_three [Finite W] {p : W → Prop} (s : Nat.card {y // p y} = 3)
    {f : Equiv.Perm W} (e : f ^ n = 1) (o : Odd n) (u : ∀ y, p y → p (f y))
    (i : p a) (c : f a = a) (j : p b) : f b = b := by
  by_contra m
  have l : a ≠ b := by rintro rfl;exact m c
  have k : a ≠ f b := by rw [← c];exact f.injective.ne l
  rcases within_three s i j (u _ j) l k (Ne.symm m) (u _ (u _ j)) with q|q|q
  · exact k (f.injective (c.trans q.symm))
  · exact m (fixed_odd e o q)
  exact m (f.injective q)

variable [Finite V] [Finite W]

theorem Board.spread (h : Board R) {p : Equiv.Perm V} {q : Equiv.Perm W}
    (w : Iso R p q) (i : p ^ n = 1) (j : q ^ n = 1) (o : Odd n)
    (r : R x a) (c : p x = x) (d : q a = a) : p = 1 ∧ q = 1 := by
  let f (u : V) := p u = u ∧ ∀ b, R u b → q b = b
  let g (b : W) := q b = b ∧ ∀ u, R u b → p u = u
  have l (u b) (e : R u b) (k : p u = u) (m : q b = b) : f u :=
    ⟨k,fun v t => holds_three (h.left u) j o
      (fun z s => by simpa [k] using (w u z).mp s) e m t⟩
  have t (u b) (e : R u b) (k : p u = u) (m : q b = b) : g b :=
    ⟨m,fun v z => holds_three (h.right b) i o
      (fun u s => by simpa [m] using (w u b).mp s) e k z⟩
  have all := h.linked f g (fun u b e =>
    ⟨fun z => t u b e z.1 (z.2 b e),fun z => l u b e (z.2 u e) z.1⟩)
  exact ⟨Equiv.ext fun z => ((all z a).mpr (t x a r c d)).1,
    Equiv.ext fun b => ((all x b).mp (l x a r c d)).1⟩

theorem Board.stationary (h : Board R) {g : motion R} (e : g ^ n = 1) (o : Odd n)
    (r : R x a) (c : L R g x = x) (d : T R g a = a) : g = 1 := by
  have w := h.spread (keep g) (by rw [← map_pow,e,map_one])
    (by rw [← map_pow,e,map_one]) o r c d
  exact motion_ext (fun u => by rw [w.1,map_one]) (fun b => by rw [w.2,map_one])

end Flags.Cubic

end
end Xu
