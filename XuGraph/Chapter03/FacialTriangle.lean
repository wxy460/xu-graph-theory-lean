import XuGraph.Chapter03.Peripheral
import XuGraph.Chapter03.TwoTerminals

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {S : Set V} {x y z : V}

theorem peripheral_of_joined {C : Finset E} (c : Chain.CycleEdges G.step C)
    (h : G.Joined S) (d : ∀ v ∈ S, ∀ i ∈ C, ¬G.Inc i v)
    (q : ∀ e ∉ C, ∃ v ∈ S, G.Inc e v) : G.Peripheral C := by
  refine ⟨c,?_⟩
  intro α f k
  by_cases a : ∃ e, e ∉ C
  · obtain ⟨e,n⟩ := a
    obtain ⟨u,m,t⟩ := q e n
    refine ⟨e,fun b l => ?_⟩
    obtain ⟨v,i,j⟩ := q b l
    let P := fun w => ∀ r, G.Inc r w → f r = f e
    have step (w r : V) (o : r ∈ S) (p : G.Adj w r) (s : P w) : P r := by
      obtain ⟨a,rw⟩ := p
      intro b d'
      exact (k b a r (d _ o) d' (by simp [Inc,rw])).trans (s a (by simp [Inc,rw]))
    have u' : P u := fun b i => k b e _ (d _ m) i t
    exact h P (fun w n' r l p => ⟨step w r l p,step r w n' (G.adj_symm p)⟩)
      u m v i u' b j
  obtain ⟨_,p,b,_⟩ := c
  cases p with
  | nil => exact False.elim (Nat.lt_irrefl 0 b.1)
  | cons e _ _ => exact ⟨e,fun w n => (a ⟨w,n⟩).elim⟩

theorem triangle_cycle [DecidableEq E] (s : G.Simple) {a b c : E} (i : G.ends a = s(x,y))
    (j : G.ends b = s(y,z)) (k : G.ends c = s(z,x)) :
    Chain.CycleEdges G.step {a,b,c} := by
  have p := distinct_adj s ⟨a,i⟩
  have q := distinct_adj s ⟨b,j⟩
  have r := distinct_adj s ⟨c,k⟩
  have ab : a ≠ b := by
    rintro rfl
    have t := Sym2.eq_iff.mp (i.symm.trans j)
    exact t.elim (fun h => p h.1) (fun h => r h.1.symm)
  have bc : b ≠ c := by
    rintro rfl
    have t := Sym2.eq_iff.mp (j.symm.trans k)
    exact t.elim (fun h => q h.1) (fun h => p h.1.symm)
  have ac : a ≠ c := by
    rintro rfl
    have t := Sym2.eq_iff.mp (i.symm.trans k)
    exact t.elim (fun h => r h.1.symm) (fun h => q h.2)
  refine ⟨x,.cons a i (.cons b j (.cons c k (.nil x))),?_,?_⟩
  · simp [Chain.IsCycle,Chain.length,Chain.vertices,Chain.edges,Chain.Trail,q,p.symm,r,ab,bc,ac]
  simp [Chain.edges]

theorem triangle_peripheral [DecidableEq E] (s : G.Simple) {a b c : E} (i : G.ends a = s(x,y))
    (j : G.ends b = s(y,z)) (k : G.ends c = s(z,x)) (h : G.Joined (aside x y z)) :
    G.Peripheral {a,b,c} := by
  apply peripheral_of_joined (triangle_cycle s i j k) h
  · intro v t e l
    simp only [Finset.mem_insert,Finset.mem_singleton] at l
    rcases l with rfl|rfl|rfl <;> simp [Inc,i,j,k,t.1,t.2.1,t.2.2]
  intro e l
  by_contra! m
  obtain ⟨⟨u,v⟩,r⟩ := (show ∃ t : V × V, G.ends e = s(t.1,t.2) from
      ⟨(G.startAt e,G.finishAt e),(G.at_pair e).symm⟩)
  change G.ends e = s(u,v) at r
  have z' (w : V) (mw : G.Inc e w) : w = x ∨ w = y ∨ w = z := by
    by_contra! d
    exact m w d mw
  have ne := distinct_adj s ⟨e,r⟩
  apply l
  have d := z' u (by simp [Inc,r])
  have f := z' v (by simp [Inc,r])
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases d with rfl|rfl|rfl <;> rcases f with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | exact .inl (s.2 (r.trans i.symm)) |
      exact .inr (.inl (s.2 (r.trans j.symm))) | exact .inr (.inr (s.2 (r.trans k.symm))) |
      exact .inl (s.2 (r.trans (Sym2.eq_swap.trans i.symm))) |
      exact .inr (.inl (s.2 (r.trans (Sym2.eq_swap.trans j.symm)))) |
      exact .inr (.inr (s.2 (r.trans (Sym2.eq_swap.trans k.symm))))

theorem Representation.face_of_triangle [Finite V] [Finite E] (R : G.PlaneGraph)
    (s : G.Simple) (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z x)
    (h : G.Joined (aside x y z)) :
    ∃ U : R.Face, R.touches U x ∧ R.touches U y ∧ R.touches U z := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  obtain ⟨e,i⟩ := a
  obtain ⟨f,j⟩ := b
  obtain ⟨g,k⟩ := c
  obtain ⟨U,m,_⟩ := R.peripheral_face (triangle_peripheral s i j k h)
  have t := (m e).mpr (by simp)
  exact ⟨U,R.touches_of_inc t (by simp [Inc,i]),R.touches_of_inc t (by simp [Inc,i]),
    R.touches_of_inc ((m f).mpr (by simp)) (by simp [Inc,j])⟩

end Xu.UGraph
