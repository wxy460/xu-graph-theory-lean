import XuGraph.Chapter07.GrayGraph

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def copies (R : V → W → Prop) (n : ℕ) (x : V × Fin n) (y : W × Fin n) :=
  x.2 = y.2 ∧ R x.1 y.1

instance [DecidableRel R] : DecidableRel (copies R n) :=
  fun _ _ => by unfold copies;infer_instance

theorem flags_copies (t : Transitive R) (n : ℕ) : Transitive (copies R n) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨u,a⟩ ⟨v,b⟩ ⟨(h : i = j),l⟩ ⟨(g : a = b),r⟩
  subst j;subst b
  obtain ⟨p,q,h,rfl,rfl⟩ := t x y u v l r
  refine ⟨Equiv.prodCongr p (Equiv.swap i a),Equiv.prodCongr q (Equiv.swap i a),
    fun z w => and_congr (Equiv.injective _).eq_iff.symm (h z.1 w.1),by simp,by simp⟩

theorem near_copies (R : V → W → Prop) (x y : V × Fin n) :
    Near (copies R n) x y ↔ x.2 = y.2 ∧ Near R x.1 y.1 := by
  constructor
  · rintro ⟨w,⟨f,a⟩,g,b⟩
    exact ⟨f.trans g.symm,w.1,a,b⟩
  rintro ⟨t,w,f,g⟩
  exact ⟨(w,x.2),⟨rfl,f⟩,t.symm,g⟩

theorem through_copies (R : V → W → Prop) :
    Through (copies R n) = copies (Through R) n := by
  have t : Near (copies R n) = copies (Near R) n :=
    funext fun a => funext fun b => propext (near_copies R a b)
  change Near (Near (copies R n)) = _
  rw [t]
  exact funext fun a => funext fun b => propext (near_copies (Near R) a b)

theorem flip_copies (R : V → W → Prop) : flip (copies R n) = copies (flip R) n :=
  funext fun _ => funext fun _ => propext (and_congr eq_comm Iff.rfl)

theorem count_copies [Fintype W] [DecidableRel R] (x : V × Fin n) :
    #{z | copies R n x z} = #{z | R x.1 z} := by
  rw [card_filter,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  by_cases h : R x.1 w <;> simp [copies,h]

namespace Gray
variable (n : ℕ) [NeZero n]

def family := diagram (copies onLine n)

theorem cubic : (family n).order = 54*n ∧ (family n).Simple ∧
    (family n).Regular 3 ∧ (family n).Semisymmetric := by
  have r : (family n).Regular 3 := by
    apply regular (R := copies onLine n)
    · intro v
      rw [count_copies,← left]
      exact regular3 _
    intro w
    change #{z | flip (copies onLine n) w z} = 3
    simp only [flip_copies,count_copies]
    exact (right (R := onLine) w.1).symm.trans (regular3 _)
  refine ⟨by simp [UGraph.order,Point,Line];ring,simple _,r,⟨3,r⟩,(flags_copies transitive n).edge,?_⟩
  intro f
  have t := four_equal (R := copies onLine n) f (0,0) ((0,0,0),0)
  simp only [flip_copies,through_copies,count_copies] at t
  exact absurd (point_ball.symm.trans (t.trans line_ball)) (by decide)

theorem unbounded (m : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (G : UGraph V E),
        m < G.order ∧ G.Simple ∧ G.Regular 3 ∧ G.Semisymmetric := by
  obtain ⟨o,s,r,t⟩ := cubic (m+1)
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,family (m+1),by rw [o];omega,s,r,t⟩

def Minimum : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (G : UGraph V E),
    G.Simple → G.Regular 3 → G.Semisymmetric → 54 ≤ G.order

end Gray

end Flags

end
end Xu
