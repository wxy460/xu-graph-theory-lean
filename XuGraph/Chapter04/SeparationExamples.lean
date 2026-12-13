import XuGraph.Chapter04.SplitFigures

namespace Xu
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem Chain.InnerPaths.minimum {V E : Type*} {R : E → V → V → Prop} {x y : V}
    {S : Finset V} {k : ℕ} (h : InnerPaths R x y k) (m : Separator R x y S) (w : S.card = k) :
    MinimumSeparator R x y S ∧ zeta R x y = k ∧ kappa R x y = k := by
  obtain ⟨T,t,e⟩ := min_separator ⟨S,m⟩
  exact ⟨⟨m,fun _ a => w.le.trans (h.bound a)⟩,h.best (fun _ a => (a.bound m).trans w.le),
    le_antisymm (m.lower.trans w.le) ((h.bound t.1).trans e.le)⟩

namespace Figure45

def p : D.DirectedWalk 0 7 := .cons 0 (y := 1) rfl
  (.cons 5 (y := 4) rfl (.cons 12 rfl (.nil 7)))
def q : D.DirectedWalk 0 7 := .cons 1 (y := 2) rfl
  (.cons 7 (y := 5) rfl (.cons 13 rfl (.nil 7)))

theorem paths : Chain.InnerPaths D.step 0 7 2 := by
  have m : p ≠ q := fun h => (by decide : p.edges ≠ q.edges) (congrArg _ h)
  have t : p.InternallyDisjoint q := by unfold Chain.InternallyDisjoint;decide
  have a : p.Path := by unfold Chain.Path Chain.Trail;decide
  have b : q.Path := by unfold Chain.Path Chain.Trail;decide
  exact ⟨[p,q],rfl,by simp [m],by simp [t],by simp [a,b]⟩

abbrev G := D.underlying
def u : G.Walk 0 7 := .cons 0 (y := 1) rfl
  (.cons 5 (y := 4) rfl (.cons 12 rfl (.nil 7)))
def v : G.Walk 0 7 := .cons 1 (y := 2) rfl
  (.cons 7 (y := 5) rfl (.cons 13 rfl (.nil 7)))
def w : G.Walk 0 7 := .cons 2 (y := 3) rfl
  (.cons 9 (y := 6) (Sym2.eq_swap ..) (.cons 14 rfl (.nil 7)))

theorem undirected_paths : Chain.InnerPaths G.step 0 7 3 := by
  have a : u ≠ v := fun h => (by decide : u.edges ≠ v.edges) (congrArg _ h)
  have b : u ≠ w := fun h => (by decide : u.edges ≠ w.edges) (congrArg _ h)
  have c : v ≠ w := fun h => (by decide : v.edges ≠ w.edges) (congrArg _ h)
  refine ⟨[u,v,w],rfl,by simp [a,b,c],?_,?_⟩
  · simp [List.pairwise_cons]
    unfold Chain.InternallyDisjoint
    decide
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl) <;> unfold Chain.Path Chain.Trail <;> decide

theorem directed :
    Chain.MinimumSeparator D.step 0 7 S ∧ Chain.zeta D.step 0 7 = 2 ∧ Chain.kappa D.step 0 7 = 2 := by
  refine paths.minimum ?_ (by decide)
  rw [Chain.separator_iff (by decide) (by decide),← D.search_iff]
  decide +kernel

theorem undirected :
    Chain.MinimumSeparator G.step 0 7 U ∧ Chain.zeta G.step 0 7 = 3 ∧ Chain.kappa G.step 0 7 = 3 := by
  refine undirected_paths.minimum ?_ (by decide)
  rw [Chain.separator_iff (by decide) (by decide),← D.both_avoiding,← DGraph.search_iff]
  decide +kernel

end Figure45

namespace Figure47

theorem minimum : Chain.MinimumSeparator D.step 0 5 {1,2} ∧
    Chain.zeta D.step 0 5 = 2 ∧ Chain.kappa D.step 0 5 = 2 := by
  refine routes.minimum ?_ (by decide)
  rw [Chain.separator_iff (by decide) (by decide),← D.search_iff]
  decide +kernel

open scoped Classical in
theorem equality :
    Chain.eta (D.splitBetween 0 5).step (.inl 0) (.inl 5) = 2 ∧
    (D.splitBetween 0 5).localEdge (.inl 0) (.inl 5) = 2 := by
  have t := D.split_equalities (x := 0) (y := 5) (by decide) (by unfold DGraph.Arc;decide)
  exact ⟨t.1.symm.trans minimum.2.1,t.2.trans minimum.2.2⟩

end Figure47
end Xu
