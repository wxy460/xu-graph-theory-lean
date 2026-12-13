import XuGraph.Chapter06.DescendingPaths

namespace Xu
variable {V E α : Type*} {G : UGraph V E} {D : DGraph V E} {x y : V} {k : ℕ}

namespace DGraph

def select (D : DGraph V E) (R : V → V → Prop) :
    DGraph V {e // R (D.tail e) (D.head e)} :=
  ⟨D.vertices,fun e => D.ends e.val⟩

theorem select_arc (D : DGraph V E) (R : V → V → Prop) (a b : V) :
    (D.select R).Arc a b ↔ D.Arc a b ∧ R a b := by
  constructor
  · rintro ⟨⟨e,h⟩,rfl'⟩
    change D.ends e = (a,b) at rfl'
    exact ⟨⟨e,rfl'⟩,by simpa [tail,head,rfl'] using h⟩
  rintro ⟨⟨e,t⟩,h⟩
  exact ⟨⟨e,by simpa [tail,head,t]⟩,t⟩

theorem select_loopless (l : D.underlying.Loopless) (R : V → V → Prop) :
    (D.select R).underlying.Loopless :=
  fun e => l e.val

theorem selected_falling [Fintype V] {f : V → ℕ}
    (m : ∀ g, D.falling f ⊆ D.falling g → D.falling g ⊆ D.falling f) :
    Chain.Acyclic (D.select (fun i j => f j < f i)).step ∧
    ∀ R : V → V → Prop, (∀ a b, D.Arc a b → f b < f a → R a b) →
    Chain.Acyclic (D.select R).step → ∀ a b, D.Arc a b → R a b → f b < f a := by
  refine ⟨acyclic_of_order _ (fun x => OrderDual.toDual (f x))
    (fun i j h => ((D.select_arc _ i j).mp h).2),?_⟩
  intro R s t a b h r
  obtain ⟨q,n⟩ := (D.select R).topological_order t
  let g v := D.order - (q v).val
  have inc (x y) (u : D.Arc x y) (p : R x y) : g y < g x := by
    have d : (q x).val < (q y).val := n x y ((D.select_arc R x y).mpr ⟨u,p⟩)
    have k : (q y).val < D.order := (q y).isLt
    unfold g
    omega
  have sub : D.falling f ⊆ D.falling g :=
    fun z hz => ⟨hz.1,inc _ _ hz.1 (s _ _ hz.1 hz.2)⟩
  exact (m g sub (show (a,b) ∈ D.falling g from ⟨h,inc _ _ h r⟩)).2

theorem falling_maximal_subgraph [Fintype V] {F : Type*} {f : V → ℕ}
    (m : ∀ g, D.falling f ⊆ D.falling g → D.falling g ⊆ D.falling f)
    (H : DGraph V F) (t : Chain.Acyclic H.step)
    (sub : ∀ a b, H.Arc a b → D.Arc a b)
    (inc : ∀ a b, D.Arc a b → f b < f a → H.Arc a b) :
    ∀ a b, H.Arc a b → f b < f a := by
  obtain ⟨q,o⟩ := H.topological_order t
  have ac := (D.select H.Arc).acyclic_of_order q fun x y h =>
    o x y ((D.select_arc _ x y).mp h).2
  exact fun a b h => (selected_falling m).2 H.Arc inc ac a b (sub a b h) h

theorem labels_chain (R : α → α → Prop) (f : V → α)
    (h : ∀ a b, D.Arc a b → R (f a) (f b)) (p : D.DirectedWalk x y) :
    (p.vertices.map f).IsChain R := by
  induction p with
  | nil => simp [Chain.vertices]
  | cons e a p ih =>
    rw [Chain.vertices,List.map_cons]
    rw [p.first_tail, List.map_cons] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨h _ _ ⟨e,a⟩,ih⟩

theorem length_lt_colors (f : V → Fin k)
    (h : ∀ a b, D.Arc a b → f a < f b) (p : D.DirectedWalk x y) :
    p.length < k := by
  have d := List.Nodup.length_le_card
    (List.Pairwise.imp (S := fun a b => a ≠ b) (fun i => ne_of_lt i)
      (labels_chain (· < ·) f h p).pairwise)
  rw [List.length_map,Chain.length_vertices,Fintype.card_fin] at d
  exact d

end DGraph

namespace UGraph
noncomputable def ascending (G : UGraph V E) (f : V → Fin k) :=
  G.orient fun e => decide (f (G.finishAt e) < f (G.startAt e))

theorem Proper.ascending {f : V → Fin k} (p : G.Proper k f) :
    ∀ a b, (G.ascending f).Arc a b → f a < f b := by
  rintro a b ⟨e,d⟩
  have n := p _ _ (show G.Adj (G.startAt e) (G.finishAt e) from ⟨e,(G.at_pair e).symm⟩)
  change (if decide (f (G.finishAt e) < f (G.startAt e)) then
    (G.finishAt e,G.startAt e) else (G.startAt e,G.finishAt e)) = (a,b) at d
  split at d
  · rename_i h
    cases d
    exact of_decide_eq_true h
  rename_i h
  cases d
  exact lt_of_le_of_ne (le_of_not_gt (mt decide_eq_true h)) n

theorem colorable_iff_short_orientation [Finite V] (l : G.Loopless) :
    G.Colorable k ↔ ∃ D : DGraph V E, G.IsOrientation D ∧
      ∀ ⦃x y⦄ (p : D.DirectedWalk x y), p.Path → p.length < k := by
  constructor
  · rintro ⟨f,t⟩
    exact ⟨G.ascending f,G.orient_valid _,fun _ _ p _ => DGraph.length_lt_colors f t.ascending p⟩
  rintro ⟨D,h,s⟩
  change D.underlying = G at h
  subst G
  apply (DGraph.path_or_colors l k).resolve_right
  rintro ⟨x,y,p,_,q,e⟩
  exact e.not_lt (s p q)

end UGraph
end Xu
