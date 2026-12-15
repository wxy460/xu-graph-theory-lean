import XuGraph.Chapter07.HSDesign

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {x y z : V} {p : Perm V}

theorem keep_near (h : p ∈ group) (a : p 0 = 0) (x : V) :
    p x ∈ neighbors 0 ↔ x ∈ neighbors 0 := by
  rw [near,near]
  have t := (relGroup_mem.mp h) 0 x
  rw [a] at t
  exact t.symm

theorem keep_far (h : p ∈ group) (a : p 0 = 0) (x : V) :
    p x ∈ distant 0 ↔ x ∈ distant 0 := by
  rw [far,far,← a,p.injective.ne_iff,← (relGroup_mem.mp h) 0 x,a]

theorem triples (a : x ∈ neighbors 0) (b : y ∈ neighbors 0) (c : z ∈ neighbors 0)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) :
    ∃ p ∈ simple, p 0 = 0 ∧ p 1 = x ∧ p 2 = y ∧ p 3 = z := by
  rw [← rank_near] at a
  obtain ⟨p,g,rfl⟩ := member.mp a
  obtain ⟨u,rfl⟩ := p.surjective y
  obtain ⟨v,rfl⟩ := p.surjective z
  have p0 := g.2 0 (by simp)
  rw [keep_near (sub g.1) p0] at b c
  have m := mem_erase.mpr ⟨(p.injective.ne_iff.mp d).symm,b⟩
  rw [← rank_other] at m
  obtain ⟨q,j,rfl⟩ := member.mp m
  obtain ⟨w,rfl⟩ := q.surjective v
  have q0 := j.2 0 (by simp)
  have q1 := j.2 1 (by simp)
  rw [keep_near (sub j.1) q0] at c
  have r : w ≠ 1 := by
    rintro rfl
    exact e (congrArg p q1.symm)
  have s := mem_erase.mpr ⟨(q.injective.ne_iff.mp (p.injective.ne_iff.mp f)).symm,
    mem_erase.mpr ⟨r,c⟩⟩
  rw [← rank_third] at s
  obtain ⟨t,k,rfl⟩ := member.mp s
  refine ⟨p * (q*t),simple.mul_mem g.1 (simple.mul_mem j.1 k.1),?_⟩
  simp [k.2 0 (by simp),k.2 1 (by simp),k.2 2 (by simp),q0,q1,p0]

def covers (x y z b : V) := b ∈ distant 0 ∧ x ∈ block b ∧ y ∈ block b ∧ z ∈ block b

instance (x y z b : V) : Decidable (covers x y z b) := by unfold covers;infer_instance

theorem unique_first : ∀ b, covers 1 2 3 b ↔ b = 23 := by decide +kernel

theorem steiner (a : x ∈ neighbors 0) (b : y ∈ neighbors 0) (c : z ∈ neighbors 0)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) :
    ∃! t, covers x y z t := by
  obtain ⟨p,h,u,rfl,rfl,rfl⟩ := triples a b c d e f
  have j (t : V) : covers (p 1) (p 2) (p 3) (p t) ↔ t = 23 := by
    simp only [covers,keep_far (sub h) u,blocks_at (sub h) u]
    exact unique_first _
  refine ⟨p 23,(j _).mpr rfl,?_⟩
  intro v hv
  obtain ⟨w,rfl⟩ := p.surjective v
  exact congrArg p ((j w).mp hv)

end HigmanSims

end
end Xu
