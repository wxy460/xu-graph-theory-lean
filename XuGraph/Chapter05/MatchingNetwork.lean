import XuGraph.Chapter05.Sides
import XuGraph.Chapter04.VertexMenger

namespace Xu.UGraph.Sides
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} (B : G.Sides)

abbrev Node (V : Type*) := Bool ⊕ V
abbrev start : Node V := .inl false
abbrev stop : Node V := .inl true
abbrev atV (v : V) : Node V := .inr v
abbrev Links := B.X ⊕ E ⊕ B.Y

def network : DGraph (Node V) B.Links where
  vertices := ⟨start⟩
  ends
    | .inl x => (start,atV x.val)
    | .inr (.inl e) => (atV (B.L e),atV (B.R e))
    | .inr (.inr y) => (atV y.val,stop)

theorem no_arc : ¬B.network.Arc start stop := by
  rintro ⟨x|e|y,k⟩ <;> simp [network,start,stop,atV] at k

def first : Set (Node V) := {start} ∪ atV '' B.X

theorem crossing {a b : Node V} {w} (d : B.network.step w a b)
    (u : a ∈ B.first) (v : b ∉ B.first) :
    ∃ e, a = atV (B.L e) ∧ b = atV (B.R e) := by
  change B.network.ends w = (a,b) at d
  rcases w with x|e|y <;> simp only [network,Prod.mk.injEq] at d <;> rcases d with ⟨rfl,rfl⟩
  · exact (v (.inr ⟨_,x.property,rfl⟩)).elim
  · exact ⟨e,rfl,rfl⟩
  rcases u with h|⟨x,m,n⟩
  · cases h
  exact (B.diff m y.property (Sum.inr.inj n)).elim

theorem through {a b : Node V} (p : B.network.DirectedWalk a b)
    (u : a ∈ B.first) (v : b ∉ B.first) :
    ∃ e, ∀ x, G.Inc e x → atV x ∈ p.vertices := by
  induction p with
  | nil => contradiction
  | @cons a b c w d p ih =>
    by_cases q : b ∈ B.first
    · obtain ⟨e,m⟩ := ih q v
      exact ⟨e,fun x h => List.mem_cons_of_mem _ (m x h)⟩
    obtain ⟨e,rfl,rfl⟩ := B.crossing d u q
    refine ⟨e,fun x h => ?_⟩
    rw [B.inc] at h
    rcases h with rfl|rfl
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ p.start_mem

theorem edges_of_paths {k} (h : Chain.InnerPaths B.network.step start stop k) :
    ∃ M, G.FreeEdges M ∧ M.ncard = k := by
  obtain ⟨P,rfl,_,d,_⟩ := h
  have u : start ∈ B.first := .inl rfl
  have v : stop ∉ B.first := by simp [first,start,stop,atV]
  choose f g using fun i => B.through (P.get i) u v
  have n (i j : Fin P.length) (m : i < j) (x) (a : G.Inc (f i) x) (b : G.Inc (f j) x) :
      False := by
    rcases (List.pairwise_iff_get.mp d i j m) (atV x) (g i x a) (g j x b) with r|r <;> cases r
  have eq (i j : Fin P.length) (x) (a : G.Inc (f i) x) (b : G.Inc (f j) x) : i = j :=
    le_antisymm (le_of_not_gt (fun t => n j i t x b a)) (le_of_not_gt (fun t => n i j t x a b))
  have inj : Function.Injective f := fun i j h => eq i j _ (B.incL (f i)) (h.symm ▸ B.incL (f j))
  refine ⟨range f,?_,by rw [ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ x a b
  exact congrArg f (eq i j x a b)

def route (e : E) : B.network.DirectedWalk start stop :=
  .cons (.inl ⟨B.L e,B.left e⟩) rfl
    (.cons (.inr (.inl e)) rfl (.cons (.inr (.inr ⟨B.R e,B.right e⟩)) rfl (.nil stop)))

def liftSet (T : Finset (Node V)) : Set V := {v | atV v ∈ T}

theorem separator_hits {T} (m : Chain.Separator B.network.step start stop T) (e : E) :
    ∃ x ∈ liftSet T, G.Inc e x := by
  obtain ⟨x,n,t⟩ := m.2.2 (B.route e)
  simp only [route,Chain.vertices,List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl|rfl
  · exact (m.1 t).elim
  · exact ⟨_,t,B.incL _⟩
  · exact ⟨_,t,B.incR _⟩
  exact (m.2.1 t).elim

theorem separator_cover [Nonempty E] {T}
    (m : Chain.Separator B.network.step start stop T) : G.VertexCover (liftSet T) := by
  obtain ⟨x,n,_⟩ := B.separator_hits m (Classical.arbitrary E)
  exact ⟨B.no_loops,inferInstance,⟨x,n⟩,B.separator_hits m⟩

theorem separator_count {T} (m : Chain.Separator B.network.step start stop T) :
    (liftSet T).ncard = T.card := by
  suffices atV '' liftSet T = (T : Set (Node V)) by
    rw [← ncard_coe_finset,← this,(show Function.Injective (atV : V → Node V) from
      fun _ _ => Sum.inr.inj).injOn.ncard_image]
  ext p
  rcases p with (_|_)|x
  · simp [atV,show (Sum.inl false : Node V) ∉ T from m.1]
  · simp [atV,show (Sum.inl true : Node V) ∉ T from m.2.1]
  simp [atV,liftSet]

end
end Xu.UGraph.Sides
