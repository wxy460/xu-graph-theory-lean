import XuGraph.Chapter06.TotalPairs
import XuGraph.Chapter06.TotalBounds
import XuGraph.Chapter06.Brooks

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

theorem inc_in_subgraph (G : UGraph V E) (H : Subgraph G.Inc) (e : H.edges) (x : H.verts) :
    (G.restrict H).Inc e x ↔ G.Inc e.val x.val := by
  rw [Inc, Inc, ← G.restrict_ends H e, Sym2.mem_map]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,a,b⟩ => Subtype.ext b ▸ a⟩

theorem EdgeColoring.subgraph (p : G.EdgeColoring k c) (H : Subgraph G.Inc) :
    (G.restrict H).EdgeColoring k (fun e => c e.val) := by
  rintro e f ⟨d,x,i,j⟩
  exact p _ _ ⟨fun a => d (Subtype.ext a),x.val,(G.inc_in_subgraph _ _ _).mp i,
    (G.inc_in_subgraph _ _ _).mp j⟩

theorem chiEdge_subgraph [Finite E] (G : UGraph V E) (H : Subgraph G.Inc) :
    (G.restrict H).chiEdge ≤ G.chiEdge := by
  obtain ⟨_,p⟩ := G.chiEdge_spec.1
  exact chiEdge_le.mpr ⟨_,p.subgraph H⟩

theorem TotalColorable.restrict (h : G.TotalColorable k) (H : Subgraph G.Inc) :
    (G.restrict H).TotalColorable k := by
  obtain ⟨u,c,t⟩ := h
  exact ⟨fun x => u x.val,_,fun x y a => t.vertex _ _ (G.restrict_adj H x y a),
    t.edge.subgraph H,fun _ _ i => t.apart ((G.inc_in_subgraph _ _ _).mp i)⟩

theorem inc_related (G : UGraph V E) (i : G.Inc e x) (j : G.Inc e y) : G.related.r x y := by
  obtain ⟨⟨a,b⟩,p⟩ := Sym2.mk_surjective (G.ends e)
  change s(a,b) = _ at p
  rw [Inc, ← p, Sym2.mem_iff] at i j
  have h : G.Adj a b := ⟨e,p.symm⟩
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact .refl
  · exact .single h
  · exact .single (G.adj_symm h)
  · exact .refl

theorem TotalColorable.localize (v : V) (t : (G.restrict (G.component v)).TotalColorable k) :
    ∃ u : V → Fin k, ∃ c : E → Fin k,
      (∀ ⦃x y⦄, G.related.r v x → G.Adj x y → u x ≠ u y) ∧
      (∀ ⦃x e f⦄, G.related.r v x → e ≠ f → G.Inc e x → G.Inc f x → c e ≠ c f) ∧
      (∀ ⦃x e⦄, G.related.r v x → G.Inc e x → c e ≠ u x) := by
  obtain ⟨u,c,p⟩ := t
  let H := G.component v
  let z := u ⟨v,G.related.refl v⟩
  refine ⟨fun x => if h : x ∈ H.verts then u ⟨x,h⟩ else z,
    fun e => if h : e ∈ H.edges then c ⟨e,h⟩ else z,?_⟩
  have mem {x e} (r : G.related.r v x) (i : G.Inc e x) : e ∈ H.edges :=
    fun _ j => G.related.trans r (G.inc_related i j)
  refine ⟨?_,?_,?_⟩
  · intro x y a b
    have ax : x ∈ H.verts := a
    have ay : y ∈ H.verts := G.related.trans a (show G.related.r x y from .single b)
    dsimp only
    rw [dif_pos ax,dif_pos ay]
    exact p.vertex _ _ (G.full_adj H (fun _ h => h) _ _ b)
  · intro x e f a d i j
    dsimp only
    rw [dif_pos (mem a i),dif_pos (mem a j)]
    exact p.edge _ _ ⟨fun r => d (congrArg Subtype.val r),⟨x,a⟩,
      (G.inc_in_subgraph _ _ _).mpr i,(G.inc_in_subgraph _ _ _).mpr j⟩
  intro x e a i
  have ax : x ∈ H.verts := a
  dsimp only
  rw [dif_pos (mem a i),dif_pos ax]
  exact p.apart ((G.inc_in_subgraph _ _ _).mpr i)

theorem total_components : G.TotalColorable k ↔
    ∀ v, (G.restrict (G.component v)).TotalColorable k := by
  refine ⟨fun a _ => a.restrict _,fun b => ?_⟩
  choose u c p using fun v => TotalColorable.localize v (b v)
  let w (x : V) := (Quotient.mk G.related x).out
  let d (e : E) := w (G.ends e).out.1
  have r (x) : G.related.r (w x) x := Quotient.exact (Quotient.out_eq _)
  have same {x y} (a : G.related.r x y) : w x = w y :=
    congrArg Quotient.out (Quotient.sound a)
  have inc {e x} (i : G.Inc e x) : d e = w x := same (G.inc_related (G.ends e).out_fst_mem i)
  refine ⟨fun x => u (w x) x,fun e => c (d e) e,?_,?_,?_⟩
  · intro x y a
    dsimp only
    rw [← same (show G.related.r x y from .single a)]
    exact (p _).1 (r x) a
  · rintro e f ⟨n,x,i,j⟩
    dsimp only
    rw [inc i,inc j]
    exact (p _).2.1 (r x) n i j
  intro e x i
  dsimp only
  rw [inc i]
  exact (p _).2.2 (r x) i

theorem TotalIndexBound.of_components [Finite V] [Finite E] (l : G.Loopless)
    (p : ∀ x, (G.restrict (G.component x)).TotalIndexBound) : G.TotalIndexBound := by
  apply TotalColorable.bound
  apply total_components.mpr
  intro x
  exact (l.restrict _).total_le.mp ((p x).trans (Nat.add_le_add_right (G.chiEdge_subgraph _) 2))

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem Connected.four_or_complete (g : G.Connected) (l : G.Loopless) (d : G.maxDegree ≤ 4) :
    G.Colorable 4 ∨ G.Complete := by
  by_cases b : G.Colorable 4
  · exact .inl b
  have q := lt_of_not_ge (mt l.chi_le.mp b)
  have h := l.chi_spec.extremal g (by omega) (lt_of_le_of_lt d q)
  exact .inr (by_contra fun n => (h.brooks (by omega) n).not_gt (lt_of_le_of_lt d q))

theorem Loopless.four_degree_total (l : G.Loopless) (d : G.maxDegree ≤ 4) :
    G.TotalIndexBound := by
  apply TotalIndexBound.of_components l
  intro x
  rcases (G.component_connected x).four_or_complete (l.restrict _) ((l.component_degree _).trans d)
      with p|p
  · exact p.four_total
  exact p.total_conjecture.index p.1

theorem Loopless.index_obstruction (l : G.Loopless) (h : ¬G.TotalIndexBound) :
    5 ≤ G.chi ∧ 5 ≤ G.maxDegree ∧ 5 ≤ G.chiEdge := by
  have x := lt_of_not_ge (fun d : G.chi ≤ 4 => h (l.chi_le.mp d).four_total)
  have y := lt_of_not_ge (fun d : G.maxDegree ≤ 4 => h (l.four_degree_total d))
  exact ⟨x,y,le_trans y l.edge_lower⟩

theorem Simple.index_component (s : G.Simple) (h : ¬G.TotalIndexBound) :
    ∃ x, let H := G.restrict (G.component x)
         ¬H.TotalIndexBound ∧ 5 ≤ H.chi ∧ 5 ≤ H.maxDegree ∧ H.maxDegree + 3 ≤ H.order := by
  obtain ⟨x,b⟩ := not_forall.mp (mt (TotalIndexBound.of_components s.1) h)
  let H := G.restrict (G.component x)
  have r : H.Simple := restrict_simple s _
  have l : H.Loopless := r.1
  obtain ⟨a,d,_⟩ := l.index_obstruction b
  have := lt_of_not_ge (mt r.dense_total_index b)
  exact ⟨x,b,a,d,show H.maxDegree + 3 ≤ H.order by omega⟩

end Xu.UGraph
