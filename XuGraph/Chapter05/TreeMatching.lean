import XuGraph.Chapter05.RegularMatching
import XuGraph.Chapter05.Factors
import XuGraph.Chapter02.BondSides

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {C : Set V} {x y : V} {e : E}

theorem singleton_side (c : G.Connected) (s : G.cut C = {e}) (b : x ∉ C)
    (a : G.Inc e x) : G.PartAfter {x} C := by
  classical
  have m : e ∈ G.cut C := by rw [s];exact rfl
  obtain ⟨u,i,v,j,k⟩ := m
  have const (P : V → Prop) (t : G.StableOn C P) (z : V) (h : z ∈ C) (f : P z) :
      C ⊆ {w | w ∈ C ∧ P w} := by
    let T := {w | w ∈ C ∧ P w}
    have l : G.cut T ⊆ G.cut C := by
      rintro d ⟨r,⟨p,q⟩,w,n,g⟩
      exact ⟨r,p,w,fun h => n ⟨h,(t _ p _ h ⟨_,g⟩).mp q⟩,g⟩
    have r : T.Nonempty := ⟨_,h,f⟩
    obtain ⟨d,h⟩ := G.connected_iff_cut.mp c T r ⟨x,fun a => b a.1⟩
    have e' : d = e := mem_singleton_iff.mp (s ▸ l h)
    exact (G.subset_same_cut c r (S := C) (fun _ a => a.1)
      (Subset.antisymm (by rw [s,← e'];exact singleton_subset_iff.mpr h) l)).ge
  refine ⟨⟨u,i⟩,fun _ h q => b ((mem_singleton_iff.mp q) ▸ h),
    fun P t z h w d f => (const P t z h f d).2,?_⟩
  rintro p r q n ⟨d,h⟩
  by_contra f
  have w : d ∈ G.cut C := ⟨p,r,q,f,h⟩
  have eq : d = e := mem_singleton_iff.mp (s ▸ w)
  rw [eq] at h
  rw [Inc,h,Sym2.mem_iff] at a
  rcases a with rfl|rfl
  · exact b r
  exact n rfl

theorem Tree.edge_part (t : G.Tree) (i : G.Inc e x) :
    ∃ C, G.PartAfter {x} C ∧ G.cut C = {e} := by
  obtain ⟨C,h⟩ := G.forest_iff_essential.mp t.2 e
  by_cases a : x ∈ C
  · have e' := (G.complement_cut C).trans h
    exact ⟨_,singleton_side t.1 e' (not_not.mpr a) i,e'⟩
  exact ⟨_,singleton_side t.1 h a i,h⟩

theorem Tree.branch_edge (t : G.Tree) (p : G.PartAfter {x} C) :
    ∃ e, G.cut C = {e} ∧ G.Inc e x := by
  obtain ⟨e,h⟩ := G.connected_iff_cut.mp t.1 C p.ne ⟨x,fun w => p.outside _ w rfl⟩
  obtain ⟨u,i,v,j,k⟩ := p.across h
  obtain rfl : v = x := j
  have a : G.Inc e v := by simp [Inc,k]
  obtain ⟨D,m,d⟩ := t.edge_part a
  obtain ⟨b,r,c,l,g⟩ := m.across (show e ∈ G.cut D by rw [d];exact rfl)
  obtain rfl : c = v := l
  have y : u = b := by
    rcases Sym2.eq_iff.mp (k.symm.trans g) with h|h
    · exact h.1
    exact h.1.trans h.2
  exact ⟨e,by rw [p.same m i (y.symm ▸ r),d],a⟩

def splitOdd (G : UGraph V E) : Set E := {e | ∃ C : Set V, G.cut C = {e} ∧ Odd C.ncard}

variable [Finite V]

theorem PerfectMatching.single_odd {M} (m : G.PerfectMatching M) (x : V) :
    G.oddCount {x} = 1 := by
  have h := (tutte m.1.1).mp ⟨_,m⟩ {x}
  rw [ncard_singleton] at h
  have u : Odd (G.oddCount {x}) := by
    rw [G.odd_parity,ncard_singleton]
    obtain ⟨i,e⟩ := m.even
    haveI := G.vertices
    have p := Nat.card_pos (α := V)
    exact ⟨i-1,by omega⟩
  obtain ⟨i,w⟩ := u
  omega

theorem even_of_single (h : ∀ x, G.oddCount {x} = 1) : Even (Nat.card V) := by
  obtain ⟨x⟩ := G.vertices
  have i := (G.odd_parity {x}).mp (by rw [h];exact ⟨0,rfl⟩)
  rw [ncard_singleton] at i
  obtain ⟨a,b⟩ := i
  exact ⟨a+1,by omega⟩

theorem split_at_vertex (t : G.Tree) (ev : Even (Nat.card V)) (a : e ∈ G.splitOdd)
    (i : G.Inc e x) : ∃ C ∈ G.oddParts {x}, G.cut C = {e} := by
  obtain ⟨C,h,o⟩ := a
  by_cases r : x ∈ C
  · have f := (G.complement_cut C).trans h
    exact ⟨_,⟨singleton_side t.1 f (not_not.mpr r) i,(odd_ncard_compl_iff ev C).mpr o⟩,f⟩
  exact ⟨_,⟨singleton_side t.1 h r i,o⟩,h⟩

theorem Tree.matching (t : G.Tree) (h : ∀ x, G.oddCount {x} = 1) :
    G.PerfectMatching G.splitOdd := by
  have ev := even_of_single h
  apply (perfect_at (G.forest_simple t.2).1).mpr
  intro x
  obtain ⟨C,w⟩ := ncard_eq_one.mp ((G.odd_count_eq {x}).symm.trans (h x))
  have m : C ∈ G.oddParts {x} := w.symm ▸ mem_singleton _
  obtain ⟨e,k,i⟩ := t.branch_edge m.1
  refine ⟨e,⟨⟨_,k,m.2⟩,i⟩,?_⟩
  rintro f ⟨a,b⟩
  obtain ⟨D,r,s⟩ := split_at_vertex t ev a b
  obtain rfl : D = C := mem_singleton_iff.mp (w ▸ r)
  exact singleton_injective (s.symm.trans k)

theorem tree_perfect (t : G.Tree) :
    (∃ M, G.PerfectMatching M) ↔ ∀ x, G.oddCount {x} = 1 :=
  ⟨by rintro ⟨_,a⟩;exact a.single_odd,fun h => ⟨_,t.matching h⟩⟩

end
end Xu.UGraph
