import XuGraph.Chapter07.BipartiteAction

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def expand (R : V → W → Prop) (l : ℕ) (x : V × Bool × Fin l) (y : W × Fin l) :=
  R x.1 y.1

instance [DecidableRel R] : DecidableRel (expand R n) :=
  fun x y => inferInstanceAs (Decidable (R x.1 y.1))

theorem Transitive.expand (t : Transitive R) (l : ℕ) : Transitive (Flags.expand R l) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨u,c⟩ ⟨v,d⟩ f g
  obtain ⟨p,q,h,rfl,rfl⟩ := t x y u v f g
  exact ⟨Equiv.prodCongr p (Equiv.swap a c),Equiv.prodCongr q (Equiv.swap b d),
    fun _ _ => h _ _,by simp,by simp⟩

def Distinct (R : V → W → Prop) := ∀ w u, (∀ v, R v w ↔ R v u) → w = u

variable [Nonempty V] [NeZero n]

theorem right_twins (s : Distinct R) {w : W} (p : ∃ v, R v w)
    (x : (V × Bool × Fin n) ⊕ W × Fin n)
    (h : ∀ y, (diagram (expand R n)).Adj (inr (w,0)) y ↔ (diagram (expand R n)).Adj x y) :
    ∃ i, x = inr (w,i) := by
  rcases x with x|⟨u,i⟩
  · obtain ⟨v,a⟩ := p
    exact (ll _ _ _ ((h (inl (v,false,0))).mp ((rl _ _ _).mpr a))).elim
  have f : w = u := s w u fun v => ((rl _ (v,false,0) _).symm.trans
    (h (inl (v,false,0)))).trans (rl _ _ _)
  exact ⟨i,by rw [f]⟩

theorem not_transitive (s : Distinct R) {v : V} {w : W} (p : R v w) (n : ℕ) [NeZero n] :
    ¬(diagram (expand R n)).VertexTransitive := by
  intro h
  obtain ⟨a,t⟩ := h (inl (v,false,0)) (inr (w,0))
  let f (b : Bool × Fin n) : (V × Bool × Fin n) ⊕ W × Fin n := inl (v,b)
  have i (b : Bool × Fin n) : ∃ j, a.val (f b) = inr (w,j) := by
    apply right_twins s ⟨v,p⟩
    intro z
    obtain ⟨u,rfl⟩ := a.val.surjective z
    rw [← t,← a.property,← a.property]
    rcases u with u|u
    · simp [f,ll]
    exact (lr _ _ _).trans (lr (expand R n) (v,b) u).symm
  choose j hj using i
  have d : Function.Injective j := by
    intro b c e
    have := a.val.injective ((hj b).trans (by rw [e,hj]))
    exact (Prod.mk.inj (inl.inj this)).2
  have := Fintype.card_le_of_injective j d
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at this
  have := NeZero.ne n
  omega

end Flags

end
end Xu
