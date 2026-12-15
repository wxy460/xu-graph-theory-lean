import XuGraph.Chapter06.ListGalvin
import XuGraph.Chapter06.ListTotal
import XuGraph.Chapter05.AlternatingComponents
import XuGraph.Chapter01.BipartiteCriterion

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open scoped symmDiff

theorem EdgeColorable.even_trail [Finite E] (h : G.EdgeColorable 2) (l : G.Loopless)
    {q : G.Walk x x} (a : q.Trail) : Even q.length := by
  obtain ⟨c,p⟩ := h
  let M := {e | e ∈ q.edgeSupport ∧ c e = 0}
  let N := {e | e ∈ q.edgeSupport ∧ c e ≠ 0}
  have one : G.FreeEdges M :=
    fun _ i _ j x f g => p.incident x f g (i.2.trans j.2.symm)
  have two : G.FreeEdges N := by
    intro i b j d x f g
    apply p.incident x f g
    have u : c i ≠ 0 := b.2
    have v : c j ≠ 0 := d.2
    omega
  have d : q.edgeSupport = M ∆ N := by
    ext i
    simp only [mem_symmDiff,M,N,mem_setOf_eq]
    tauto
  obtain ⟨a',b',r⟩ := Alternation.phased one two a d.subset
  apply r.primary.closed_even l a one
  rwa [switched,d,symmDiff_symmDiff_cancel_left]

theorem EdgeColorable.two_bipartite [Nontrivial V] [Finite E] (h : G.EdgeColorable 2)
    (l : G.Loopless) : G.Bipartite := by
  refine G.bipartite_iff_no_odd.mpr ⟨inferInstance,?_⟩
  rintro ⟨x,p,w,d⟩
  exact Nat.not_even_iff_odd.mpr d (h.even_trail l w.2.2)

theorem EdgeColorable.two_lists [Finite E] (h : G.EdgeColorable 2) (l : G.Loopless) :
    G.ListEdgeColorable 2 := by
  rcases subsingleton_or_nontrivial V with v|v
  · haveI : IsEmpty E := by
      constructor
      intro i
      obtain ⟨⟨x,y⟩,t⟩ := Sym2.mk_surjective (G.ends i)
      have e := Subsingleton.elim x y
      subst y
      exact l i (by rw [Loop,← t];rfl)
    intro L _
    exact ⟨isEmptyElim,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  exact edge_list_le.mp ((h.two_bipartite l).edge_list.le.trans (chiEdge_le.mpr h))

theorem EdgeColoring.with_four [Finite E] {u : V → Fin 4} (p : G.EdgeColoring k c)
    (h : 2 ≤ k) (a : G.Proper 4 u) :
    ∃ t : E → Fin (k+2), G.TotalColoring (k+2) (fun x => (u x).castLE (by omega)) t ∧
      ∀ e, 2 ≤ (c e).val → (t e).val = (c e).val + 2 := by
  let B := {e // (c e).val < 2}
  let H : UGraph V B := ⟨G.vertices,fun e => G.ends e.val⟩
  have b : H.EdgeColorable 2 := by
    refine ⟨fun e => ⟨(c e.val).val,e.property⟩,?_⟩
    rintro e f ⟨d,x,i,j⟩ t
    exact p e.val f.val ⟨fun s => d (Subtype.ext s),x,i,j⟩ (Fin.ext (congrArg (@Fin.val 2) t))
  have l : H.Proper (2+2) u := fun x y ⟨e,d⟩ => a x y ⟨e.val,d⟩
  obtain ⟨r,q⟩ := l.list_total (b.two_lists l.loopless)
  let t (e : E) : Fin (k+2) := if d : (c e).val < 2 then
    (r ⟨e,d⟩).castLE (by omega) else ⟨(c e).val+2,by omega⟩
  refine ⟨t,⟨fun x y j e => a _ _ j (Fin.ext (congrArg (@Fin.val (k+2)) e)),?_,?_⟩,?_⟩
  · rintro e f ⟨d,x,i,j⟩ w
    have v := congrArg Fin.val w
    dsimp only [t] at v
    split at v <;> split at v
    · rename_i h₁ h₂
      exact q.edge ⟨e,h₁⟩ ⟨f,h₂⟩ ⟨fun m => d (congrArg Subtype.val m),x,i,j⟩ (Fin.ext v)
    · simp only [Fin.val_castLE] at v
      omega
    · simp only [Fin.val_castLE] at v
      omega
    exact p e f ⟨d,x,i,j⟩ (Fin.ext (Nat.add_right_cancel v))
  · intro e x i w
    have v := congrArg Fin.val w
    dsimp only [t] at v
    split at v
    · rename_i h₁
      exact q.apart (e := ⟨e,h₁⟩) (x := x) i (Fin.ext v)
    change (c e).val+2 = (u x).val at v
    omega
  intro e z
  simp only [t,dif_neg (not_lt.mpr z)]

theorem Colorable.four_total [Finite V] [Finite E] (a : G.Colorable 4) : G.TotalIndexBound := by
  obtain ⟨u,t⟩ := a
  by_cases d : 2 ≤ G.chiEdge
  · obtain ⟨c,h⟩ := G.chiEdge_spec.1
    obtain ⟨f,b,_⟩ := h.with_four d t
    exact (show G.TotalColorable (G.chiEdge+2) from ⟨_,f,b⟩).bound
  by_cases l : Nontrivial V
  · exact ((chiEdge_le.mp (le_of_not_ge d)).two_bipartite t.loopless).total
  haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp l
  have q : G.Colorable 2 := ⟨fun _ => 0,fun x y e => (t x y e (congrArg u (Subsingleton.elim x y))).elim⟩
  unfold TotalIndexBound
  rw [add_comm]
  exact (q.total G.chiEdge_spec.1).bound

end Xu.UGraph
