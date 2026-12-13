import XuGraph.Chapter05.TwoFactors

universe u v
namespace Xu.UGraph

def TwoPrinciple (k : ℕ) := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] (G : UGraph V E), G.Regular (2*k) → ∃ S, G.Factor 2 S

def OnePrinciple (k : ℕ) := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] (G : UGraph V E), G.Sides → G.Regular k → ∃ S, G.Factor 1 S

variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F} {k : ℕ}

def Sides.repeatEdges (B : G.Sides) : (G.overlay G).Sides where
  X := B.X
  Y := B.Y
  xne := B.xne
  yne := B.yne
  total := B.total
  apart := B.apart
  cross := by rintro (e|e) <;> exact B.cross e

theorem PerfectMatching.project {M : Set F} (h : H.PerfectMatching M) (l : G.Loopless)
    (p : F → E) (a : ∀ f, G.ends (p f) = H.ends f) : G.PerfectMatching (p '' M) := by
  apply (perfect_at l).mpr
  intro x
  obtain ⟨e,⟨m,i⟩,u⟩ := (perfect_at h.1.1).mp h x
  refine ⟨p e,⟨⟨e,m,rfl⟩,by rwa [Inc,a]⟩,?_⟩
  rintro _ ⟨⟨f,d,rfl⟩,b⟩
  exact congrArg p (u f ⟨d,by rwa [Inc,a] at b⟩)

theorem TwoPrinciple.one (h : TwoPrinciple.{u,v} k) : OnePrinciple.{u,v} k := by
  intro X Y _ _ _ G B r
  classical
  have t : (G.overlay G).Regular (2*k) := fun x => by rw [G.overlay_degree,r x,two_mul]
  obtain ⟨S,a⟩ := h _ t
  obtain ⟨M,u⟩ := (B.repeatEdges.restrict S).regular_perfect (by decide) (factor_iff.mp a)
  let p : S → Y := fun e => Sum.elim id id e.val
  have z := u.project B.no_loops p (by rintro ⟨e|e,_⟩ <;> rfl)
  exact ⟨(p '' M).toFinset,(one_factor B.no_loops).mpr (by simpa using z)⟩

theorem OnePrinciple.two (h : OnePrinciple.{u,v} k) : TwoPrinciple.{u,v} k := by
  intro X Y _ _ _ G r
  haveI := G.vertices
  obtain ⟨D,t,a⟩ := orient_regular r
  obtain ⟨S,b⟩ := h _ (Ports.sides D.tail D.head) (D.split_regular a)
  rw [← show D.underlying = G from t]
  exact ⟨S,D.combine_halves b⟩

theorem principles_iff (k : ℕ) : TwoPrinciple.{u,v} k ↔ OnePrinciple.{u,v} k :=
  ⟨TwoPrinciple.one,OnePrinciple.two⟩

end Xu.UGraph
