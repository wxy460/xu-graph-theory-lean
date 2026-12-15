import XuGraph.Chapter07.GrayFlagSteps

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {I J : Type} {D : Bool → I → Bool → I} {L₀ : I → Flag R}

def tally [DecidableEq I] (D : Bool → I → Bool → I) : ℕ → Bool → I → I → ℕ
  | 0, _, i, j => if i = j then 1 else 0
  | n+1, s, i, j => tally D n (!s) (D s i false) j + tally D n (!s) (D s i true) j

variable {L₁ : I ≃ Flag R}

theorem Follows.two (z : Follows L₀ D) (s : Bool) (i : I) :
    D s i false ≠ D s i true := fun h => z.apart s i (congrArg L₀ h)

theorem Follows.other [Finite V] [Finite W] (z : Follows L₁ D) (h : Board R)
    (s : Bool) (i j : I) (k : Joint s (L₁ i) (L₁ j)) (u : j ≠ i) :
    j = D s i false ∨ j = D s i true := by
  obtain ⟨t,a⟩ := z.exhaust h s i (L₁ j) k (L₁.injective.ne u)
  cases t
  · exact .inl (L₁.injective a)
  exact .inr (L₁.injective a)

theorem Follows.uniform [Finite V] [Finite W] [DecidableEq I] (z : Follows L₁ D) (h : Board R)
    (e : Equiv.Perm I) (w : ∀ s i j, Joint s (L₁ i) (L₁ j) → Joint s (L₁ (e i)) (L₁ (e j)))
    (n : ℕ) (s : Bool) (i j : I) : tally D n s (e i) (e j) = tally D n s i j := by
  induction n generalizing i s with
  | zero => simp [tally]
  | succ n ih =>
    have a (t) : e (D s i t) = D s (e i) false ∨ e (D s i t) = D s (e i) true :=
      z.other h s _ _ (w s _ _ (z.meet s i t))
        (e.injective.ne fun c => z.move s i t (congrArg L₁ c))
    rw [tally,tally,← ih (!s) (D s i false),← ih (!s) (D s i true)]
    have u := e.injective.ne (z.two s i)
    rcases a false with b|b <;> rcases a true with c|c
    · exact (u (b.trans c.symm)).elim
    · rw [b,c]
    · rw [b,c,add_comm]
    exact (u (b.trans c.symm)).elim

theorem Plays.return_count [Finite V] [Finite W] [DecidableEq I]
    (z : Plays R D) (h : Board R) (n : ℕ) (s : Bool) (i j : I) :
    tally D n s i i = tally D n s j j := by
  obtain ⟨u,a⟩ := z
  obtain ⟨g,w⟩ := h.flags.exists_smul_eq (u j) (u i)
  let e := u.trans ((MulAction.toPerm g).trans u.symm)
  have f (t : I) : u (e t) = g • u t := u.apply_symm_apply _
  have b : e j = i := u.injective ((f j).trans w)
  have q (s i k) (v : Joint s (u i) (u k)) : Joint s (u (e i)) (u (e k)) := by
    rw [f,f]
    cases s
    · exact congrArg (L R g) v
    exact congrArg (T R g) v
  simpa only [b] using a.uniform h e q n s j j

theorem Plays.constant [Finite V] [Finite W] (z : Plays R D) (h : Board R)
    (f : I → A) (w : ∀ s i t, f (D s i t) = f i) (i j : I) : f i = f j := by
  obtain ⟨u,a⟩ := z
  have k : f i = f (u.symm (u j)) := by
    apply h.flag_const (fun e => f i = f (u.symm e)) _ (u i) (u j) (by simp)
    intro s x y b c
    obtain ⟨r,rfl⟩ := u.surjective x
    obtain ⟨t,rfl⟩ := u.surjective y
    simp only [Equiv.symm_apply_apply] at c ⊢
    by_cases m : t = r
    · rwa [m]
    rcases a.other h s r t b m with rfl|rfl <;> rwa [w]
  simpa using k

end Flags.Cubic

end
end Xu
