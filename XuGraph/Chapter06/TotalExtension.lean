import XuGraph.Chapter06.Uyar.Process
import XuGraph.Chapter06.Uyar.Repair
import XuGraph.Chapter06.TotalComponents

namespace Xu.UGraph
open Set Uyar.Construction
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {x y z : V} {e f : E}
  {c : E → Fin k} {p : V → Fin (k+3)}

noncomputable def edgeMatrix (G : UGraph V E) (c : E → Fin k) (x y : V) : ℕ :=
  Function.extend G.ends (fun e => (c e).val) (fun _ => 0) s(x,y)

def vertexConflicts (G : UGraph V E) (p : V → Fin (k+3)) (c : E → Fin k) :=
  {x | ∃ e, G.Inc e x ∧ (p x).val = (c e).val}

theorem edgeMatrix_entry (s : G.Simple) (u : G.ends e = s(x,y)) :
    G.edgeMatrix c x y = (c e).val := by
  rw [edgeMatrix,← u,s.2.extend_apply]

theorem edgeMatrix_bound (s : G.Simple) (a : G.Adj x y) :
    G.edgeMatrix c x y < k := by
  obtain ⟨e,h⟩ := a
  rw [edgeMatrix_entry s h]
  exact (c e).isLt

theorem EdgeColoring.inputs (s : G.Simple) (h : G.EdgeColoring k c) (v : G.Proper (k+3) p) :
    Inputs (G.toSimpleGraph s) (fun x => (p x).val) (G.edgeMatrix c) (G.vertexConflicts p c) := by
  refine ⟨fun _ _ a eq => v _ _ a (Fin.ext eq),?_,?_,?_⟩
  · intro a b
    rw [edgeMatrix,edgeMatrix,show s(a,b) = s(b,a) from Sym2.eq_swap]
  · rintro a b d ⟨e,u⟩ ⟨f,w⟩ eq
    have i : G.Inc e a := by rw [Inc,u];simp
    have j : G.Inc f a := by rw [Inc,w];simp
    have r := h.incident a i j (Fin.ext (by rwa [edgeMatrix_entry s u, edgeMatrix_entry s w] at eq))
    subst f
    rcases Sym2.eq_iff.mp (u.symm.trans w) with g|g
    · exact g.2
    exact g.2.trans g.1
  rintro a b ⟨e,u⟩ eq
  exact ⟨e,by rw [Inc,u];simp,eq.trans (edgeMatrix_entry s u)⟩

def extraEdges (d : E → Fin (k+3)) := {e | k ≤ (d e).val}

def Assigned (G : UGraph V E) (p : V → Fin (k+3)) (c : E → Fin k) (d : E → Fin (k+3)) :=
  G.TotalColoring (k+3) p d ∧
  (∀ e, (∀ x, G.Inc e x → x ∉ G.vertexConflicts p c) → (d e).val = (c e).val) ∧
  ∃ a : ↥(extraEdges d) ↪ ↥(G.vertexConflicts p c), ∀ e, G.Inc e.val (a e).val

theorem Assigned.count [Finite E] [Finite V] {d : E → Fin (k+3)} (a : G.Assigned p c d) :
    (extraEdges d).ncard ≤ (G.vertexConflicts p c).ncard := by
  obtain ⟨_,_,i,_⟩ := a
  simpa using Nat.card_le_card_of_injective i i.injective

theorem assign_blanks (s : G.Simple) {d : E → Fin (k+3)} {F : V → V → Prop}
    (t : Controlled (fun x => (p x).val) (G.vertexConflicts p c) k F)
    (q : ∀ ⦃e x y⦄, G.ends e = s(x,y) → e ∈ extraEdges d → Blank F x y) :
    ∃ a : ↥(extraEdges d) ↪ ↥(G.vertexConflicts p c), ∀ e, G.Inc e.val (a e).val := by
  have assign (i : extraEdges d) : ∃ x : G.vertexConflicts p c, ∃ y,
      F x.val y ∧ G.ends i.val = s(x.val,y) := by
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends i.val)
    rcases q h.symm i.property with a | a
    · exact ⟨⟨_,t.support a⟩,_,a,h.symm⟩
    exact ⟨⟨_,t.support a⟩,_,a,h.symm.trans (Sym2.eq_swap ..)⟩
  choose u z b w using assign
  have inj : Function.Injective u := by
    intro i j eq
    have r := b i
    rw [eq] at r
    exact Subtype.ext (s.2 (by rw [w i,w j,eq,t.out r (b j)]))
  refine ⟨⟨u,inj⟩,fun i => ?_⟩
  change (u i).val ∈ G.ends i.val
  rw [w i]
  simp

theorem EdgeColoring.extend_prescribed [Fintype V] (s : G.Simple)
    (h : G.EdgeColoring k c) (v : G.Proper (k+3) p) :
    ∃ d, G.Assigned p c d := by
  obtain ⟨F,g,t⟩ := (h.inputs s v).process k
  obtain ⟨r,b⟩ := t.control.repair
  let u (x y : V) := if Blank F x y then r x y else g x y
  have us (x y) : u x y = u y x := by
    have eq : Blank F x y ↔ Blank F y x := or_comm
    simp only [u,eq,b.symm x y,t.symm x y]
  have safe {x y : V} (a : G.Adj x y) : u x y < k+3 ∧ u x y ≠ (p x).val ∧
      (k ≤ u x y ↔ Blank F x y) := by
    by_cases f : Blank F x y
    · rw [show u x y = _ from if_pos f]
      obtain ⟨l,i,j⟩ := b.valid f
      exact ⟨i,j,iff_of_true l f⟩
    rw [show u x y = _ from if_neg f]
    obtain ⟨i,j⟩ := t.valid a f (edgeMatrix_bound s a)
    exact ⟨by omega,j,iff_of_false i.not_ge f⟩
  have row {x y z : V} (a : G.Adj x y) (a' : G.Adj x z) (eq : u x y = u x z) : y = z := by
    have iff : Blank F x y ↔ Blank F x z := by
      rw [← (safe a).2.2,← (safe a').2.2,eq]
    by_cases f : Blank F x y
    · rw [show u x y = _ from if_pos f,show u x z = _ from if_pos (iff.mp f)] at eq
      exact b.proper f (iff.mp f) eq
    have f' := mt iff.mpr f
    rw [show u x y = _ from if_neg f,show u x z = _ from if_neg f'] at eq
    exact t.proper a a' f f' eq
  let val (e : E) := Sym2.lift ⟨u,us⟩ (G.ends e)
  have atEnds {x y e} (l : G.ends e = s(x,y)) : val e = u x y := by
    unfold val
    rw [l];rfl
  have bound (e : E) : val e < k+3 := by
    obtain ⟨⟨a,z⟩,q⟩ := Sym2.mk_surjective (G.ends e)
    rw [atEnds q.symm]
    exact (safe ⟨e,q.symm⟩).1
  let d (e : E) : Fin (k+3) := ⟨val e,bound e⟩
  refine ⟨d,⟨v,?_,?_⟩,?_,assign_blanks s t.control ?_⟩
  · rintro e f ⟨n,x,i,j⟩ eq
    obtain ⟨y,w⟩ := Sym2.mem_iff_exists.mp i
    obtain ⟨z,a⟩ := Sym2.mem_iff_exists.mp j
    have same : val e = val f := congrArg Fin.val eq
    rw [atEnds w,atEnds a] at same
    exact n (s.2 (by rw [w,a,row ⟨e,w⟩ ⟨f,a⟩ same]))
  · intro e x i eq
    obtain ⟨y,w⟩ := Sym2.mem_iff_exists.mp i
    exact (safe ⟨e,w⟩).2.1 ((atEnds w).symm.trans (congrArg Fin.val eq))
  · intro e no
    obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = _ at a
    have i := no x (by rw [Inc,← a];simp)
    have j := no y (by rw [Inc,← a];simp)
    have f : ¬Blank F x y := fun o => o.elim (fun w => i (t.control.support w))
      (fun w => j (t.control.support w))
    change val e = _
    rw [atEnds a.symm,show u x y = _ from if_neg f,t.stable ⟨e,a.symm⟩ i j,edgeMatrix_entry s a.symm]
  intro e x y l a
  change k ≤ val e at a
  rw [atEnds l] at a
  exact (safe ⟨e,l⟩).2.2.mp a
theorem Simple.three_extension [Finite V] (s : G.Simple)
    (h : G.EdgeColorable k) (v : G.Proper (k+3) p) :
    ∃ d, G.TotalColoring (k+3) p d := by
  letI := Fintype.ofFinite V
  obtain ⟨_,a⟩ := h
  obtain ⟨d,b⟩ := a.extend_prescribed s v
  exact ⟨d,b.1⟩

theorem Simple.total_three [Finite V] [Finite E] (s : G.Simple) : G.chiTotal ≤ G.chiEdge + 3 := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  have l : G.Loopless := s.1
  obtain ⟨u,v⟩ := l.max_colors.mono (show G.maxDegree+1 ≤ G.chiEdge + 3 by
    have := l.edge_lower
    omega)
  obtain ⟨d,r⟩ := s.three_extension G.chiEdge_spec.1 v
  exact TotalColorable.bound ⟨u,d,r⟩

theorem Simple.total_four [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple) :
    G.chiTotal ≤ G.maxDegree + 4 :=
  s.total_three.trans (Nat.add_le_add_right (vizing s).2 3)

end Xu.UGraph
