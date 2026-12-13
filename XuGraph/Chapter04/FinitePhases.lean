import XuGraph.Chapter04.Auxiliary

namespace Xu

theorem finite_phases {X : Type*} (step : ℝ → X → X → Prop)
    (finite : {r | ∃ g f, step r g f}.Finite)
    (progress : ∀ r g f, step r g f → ∃ P : X → Prop, ∃ k : X → ℕ, P f ∧
      ∀ u, P u → ∀ s v, step s v u → r ≤ s ∧ (s = r → P v ∧ k v < k u)) :
    WellFounded (fun g f => ∃ r, step r g f) := by
  classical
  let R := fun g f => ∃ r, step r g f
  have more (u : X) (h : ¬Acc R u) : ∃ s v, step s v u ∧ ¬Acc R v := by
    by_contra! b
    exact h (Acc.intro _ (by rintro v ⟨s,t⟩; exact b s v t))
  refine ⟨fun x => ?_⟩
  change Acc R x
  by_contra z
  let F := {r | ∃ u v, step r v u ∧ ¬Acc R u}
  have fin : F.Finite := finite.subset (by rintro r ⟨u,v,t,_⟩;exact ⟨v,u,t⟩)
  obtain ⟨s,y,t,_⟩ := more x z
  obtain ⟨r,⟨f,g,a,b⟩,m⟩ := fin.exists_maximal (show F.Nonempty from ⟨s,x,y,t,z⟩)
  obtain ⟨P,k,h,l⟩ := progress r g f a
  have ne : ∃ n : ℕ, ∃ u, P u ∧ ¬Acc R u ∧ k u = n := ⟨_,f,h,b,rfl⟩
  obtain ⟨u,w,d,e⟩ := Nat.find_spec ne
  obtain ⟨i,v,q,o⟩ := more u d
  obtain ⟨j,c⟩ := l u w i v q
  obtain ⟨p,lt⟩ := c (le_antisymm (m ⟨u,v,q,d⟩ j) j)
  exact lt.not_ge (e.symm ▸ Nat.find_min' ne ⟨v,p,o,rfl⟩)

theorem finite_finish {X : Type*} {R : X → X → Prop} (w : WellFounded R) (x : X) :
    ∃ y, Relation.ReflTransGen R y x ∧ ¬∃ z, R z y := by
  induction x using w.induction with
  | h x ih =>
    by_cases m : ∃ z, R z x
    · obtain ⟨z,a⟩ := m
      obtain ⟨y,t,b⟩ := ih z a
      exact ⟨y,t.tail a,b⟩
    exact ⟨x,.refl,m⟩

end Xu
