import XuGraph.Chapter07.DoubleDesign

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def Near (R : V → W → Prop) (x y : V) := ∃ w, R x w ∧ R y w

def Close (R : V → W → Prop) := ∀ x y, ∃ z, Near R x z ∧ Near R z y

variable [Nonempty V]

theorem connected (a : Close R) (b : ∀ w, ∃ v, R v w) : (diagram R).Connected := by
  have i {x y : V} (h : Near R x y) :
      Relation.ReflTransGen (diagram R).Adj (inl x) (inl y) := by
    obtain ⟨w,f,g⟩ := h
    exact (Relation.ReflTransGen.single ((lr _ _ _).mpr f)).tail ((rl _ _ _).mpr g)
  have j (x : V) (y) : Relation.ReflTransGen (diagram R).Adj (inl x) y := by
    have base (z) : Relation.ReflTransGen (diagram R).Adj (inl x) (inl z) := by
      obtain ⟨t,u,v⟩ := a x z
      exact (i u).trans (i v)
    rcases y with y | y
    · exact base y
    obtain ⟨v,h⟩ := b y
    exact (base v).tail ((lr _ _ _).mpr h)
  rintro (x|x) y
  · exact j x y
  obtain ⟨v,h⟩ := b x
  exact (j v y).head ((rl _ _ _).mpr h)

variable [Fintype V] [Fintype W] [DecidableRel R]

structure Seed (R : V → W → Prop) [DecidableRel R] (m k : ℕ) : Prop where
  points : Fintype.card V = m
  blocks : Fintype.card W = 2*m
  flags : Transitive R
  distinct : Distinct R
  near : Close R
  hit : ∀ w, ∃ x, R x w
  degree : ∀ v, #{w | R v w} = k

theorem Seed.width (s : Seed R m k) (w : W) : 2 * #{x | R x w} = k := by
  have c (u : W) : #{x | R x u} = #{x | R x w} := by
    obtain ⟨a,f⟩ := s.hit u
    obtain ⟨b,g⟩ := s.hit w
    obtain ⟨p,q,h,_,rfl⟩ := s.flags a u b w f g
    rw [card_filter,card_filter]
    exact Fintype.sum_equiv p _ _ fun x => if_congr (h _ _) rfl rfl
  have h : ∑ v : V, #{u | R v u} = ∑ u : W, #{v | R v u} := by
    simp_rw [card_filter]
    exact Finset.sum_comm
  simp_rw [s.degree,c] at h
  simp only [sum_const,card_univ,smul_eq_mul,s.points,s.blocks] at h
  have p : 0 < m := s.points ▸ Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_left p
  rw [← mul_assoc,mul_comm m, h]

theorem Seed.expanded (s : Seed R m k) (n : ℕ) [NeZero n] [DecidableEq V] [DecidableEq W] :
    let G := diagram (expand R n)
    G.order = 4*(m*n) ∧ G.Simple ∧ G.Connected ∧ G.Regular (k*n) ∧ G.Semisymmetric := by
  have r : (diagram (expand R n)).Regular (k*n) := by
    apply regular
    · intro v
      rw [← s.degree v.1,card_filter,card_filter,Fintype.sum_prod_type,Finset.sum_mul]
      apply sum_congr rfl
      intro w _
      by_cases h : R v.1 w <;> simp [expand,h]
    intro w
    rw [← s.width w.1,card_filter,card_filter,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro v _
    by_cases h : R v w.1 <;> simp [expand,h,mul_comm]
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨_,⟨w,f,_⟩,_⟩ := s.near x x
  refine ⟨?_,simple _,connected ?_ ?_,r,⟨_,r⟩,(s.flags.expand n).edge,not_transitive s.distinct f n⟩
  · simp [UGraph.order,s.points,s.blocks]; ring
  · intro a b
    obtain ⟨z,⟨i,u,v⟩,⟨j,t,r⟩⟩ := s.near a.1 b.1
    exact ⟨(z,false,0),⟨(i,0),u,v⟩,⟨(j,0),t,r⟩⟩
  intro u
  obtain ⟨z,t⟩ := s.hit u.1
  exact ⟨(z,false,0),t⟩

end Flags

end
end Xu
