import XuGraph.Chapter01.LineCycle
import XuGraph.Chapter01.Isomorphisms

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E)

theorem at_most_two {a : E} {x y z : V} (hx : G.Inc a x) (hy : G.Inc a y)
    (hz : G.Inc a z) : x = y ∨ x = z ∨ y = z := by
  by_cases ne : x = y
  · exact .inl ne
  have eq := (Sym2.mem_and_mem_iff ne).mp ⟨hx,hy⟩
  unfold Inc at hz
  rw [eq,Sym2.mem_iff] at hz
  exact .inr (hz.imp Eq.symm Eq.symm)

theorem line_claw_free {a b c d : E} (ab : G.line.Adj a b) (ac : G.line.Adj a c)
    (ad : G.line.Adj a d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    G.line.Adj b c ∨ G.line.Adj b d ∨ G.line.Adj c d := by
  obtain ⟨x,ax,bx⟩ := ab.2
  obtain ⟨y,ay,cy⟩ := ac.2
  obtain ⟨z,az,dz⟩ := ad.2
  rcases G.at_most_two ax ay az with e|e|e
  · exact .inl ⟨bc,x,bx,e.symm ▸ cy⟩
  · exact .inr (.inl ⟨bd,x,bx,e.symm ▸ dz⟩)
  · exact .inr (.inr ⟨cd,y,cy,e.symm ▸ dz⟩)

theorem line_no_five_minus_edge (s : G.Simple) {a b c d e : E} (ne : a ≠ b)
    (ab : ¬ G.line.Adj a b)
    (ac : G.line.Adj a c) (ad : G.line.Adj a d) (ae : G.line.Adj a e)
    (bc : G.line.Adj b c) (bd : G.line.Adj b d) (be : G.line.Adj b e)
    (cd : G.line.Adj c d) (ce : G.line.Adj c e) (de : G.line.Adj d e) : False := by
  have dis {x y} (ax : G.Inc a x) (by' : G.Inc b y) : x ≠ y :=
    fun eq => ab ⟨ne,x,ax,eq.symm ▸ by'⟩
  have splitEdge {i : E} (ai : G.line.Adj a i) (bi : G.line.Adj b i) :
      ∃ x y, G.Inc a x ∧ G.Inc b y ∧ G.ends i = s(x,y) := by
    obtain ⟨x,ax,ix⟩ := ai.2
    obtain ⟨y,by',iy⟩ := bi.2
    exact ⟨x,y,ax,by',(Sym2.mem_and_mem_iff (dis ax by')).mp ⟨ix,iy⟩⟩
  have meet {i j : E} {x y u v} (ax : G.Inc a x) (by' : G.Inc b y) (hi : G.ends i = s(x,y))
      (au : G.Inc a u) (bv : G.Inc b v) (hj : G.ends j = s(u,v)) (ij : G.line.Adj i j) :
      (x = u ∨ y = v) ∧ ¬ (x = u ∧ y = v) := by
    have m := ((G.line_adj hi).mp ij).2
    unfold Inc at m
    rw [hj,Sym2.mem_iff,Sym2.mem_iff] at m
    refine ⟨?_,fun ⟨r,t⟩ => ij.ne (s.2 (by rw [hi,hj,r,t]))⟩
    exact m.elim (fun h => .inl (h.resolve_right (dis ax bv)))
      (fun h => .inr (h.resolve_left (dis au by').symm))
  obtain ⟨x,y,ax,by',hc⟩ := splitEdge ac bc
  obtain ⟨u,v,au,bv,hd⟩ := splitEdge ad bd
  obtain ⟨r,t,ar,bt,he⟩ := splitEdge ae be
  have p := meet ax by' hc au bv hd cd
  have q := meet ax by' hc ar bt he ce
  have w := meet au bv hd ar bt he de
  have leftPair := G.at_most_two ax au ar
  have rightPair := G.at_most_two by' bv bt
  grind

def fiveParallelExample : UGraph (Fin 4) (Fin 5) :=
  ⟨inferInstance,fun i => if i = 0 then s(0,1) else if i = 1 then s(2,3) else s(0,2)⟩

theorem five_minus_edge_example :
    fiveParallelExample.Multigraph ∧
    ∀ i j : Fin 5, fiveParallelExample.line.Adj i j ↔
      i ≠ j ∧ ¬(i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) := by
  exact ⟨⟨2,3,by decide,rfl⟩,by decide +kernel⟩

def twoParallel : UGraph Bool Bool := ⟨inferInstance,fun _ => s(false,true)⟩

def oneLoop : UGraph Unit Unit := ⟨inferInstance,fun _ => s((),())⟩

theorem parallel_line_counts : twoParallel.Regular 2 ∧
    twoParallel.line.degree false = 1 ∧ twoParallel.edgeDegree false = 2 ∧
    twoParallel.line.edgeFinset.card = 1 ∧
    2 * twoParallel.line.edgeFinset.card + 2 * twoParallel.size ≠
      ∑ x, (twoParallel.degree x)^2 := by
  unfold Regular
  decide +kernel

theorem loop_star_count :
    oneLoop.degree () = 2 ∧ (oneLoop.incidentEdges ()).card = 1 := by decide +kernel

def asGraph {W : Type*} [Nonempty W] (H : SimpleGraph W) : UGraph W H.edgeSet :=
  ⟨inferInstance,Subtype.val⟩

theorem asGraph_simple {W : Type*} [Nonempty W] (H : SimpleGraph W) :
    (asGraph H).Simple :=
  ⟨fun e => H.not_isDiag_of_mem_edgeSet e.property,Subtype.val_injective⟩

theorem asGraph_adj {W : Type*} [Nonempty W] (H : SimpleGraph W) (x y : W) :
    (asGraph H).Adj x y ↔ H.Adj x y := by
  refine ⟨?_,fun a => ⟨⟨s(x,y),H.mem_edgeSet.mpr a⟩,rfl⟩⟩
  rintro ⟨e,h⟩
  exact H.mem_edgeSet.mp ((show e.val = s(x,y) from h) ▸ e.property)

theorem parallel_cycle : twoParallel.CycleGraph ∧
    ¬ twoParallel.Isomorphic (asGraph twoParallel.line) := by
  refine ⟨⟨?_,parallel_line_counts.1⟩,?_⟩
  · intro x y
    cases x <;> cases y
    · exact .refl
    · exact .single ⟨false,rfl⟩
    · exact .single ⟨false,Sym2.eq_swap⟩
    · exact .refl
  · intro iso
    have eq := (iso_counts iso).2
    change Fintype.card Bool = Fintype.card twoParallel.line.edgeSet at eq
    rw [Fintype.card_bool,twoParallel.line.card_edgeSet,parallel_line_counts.2.2.2.1] at eq
    contradiction

end Xu.UGraph
