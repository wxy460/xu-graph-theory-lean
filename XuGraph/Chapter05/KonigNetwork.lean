import XuGraph.Chapter05.Konig

namespace Xu.UGraph.Sides
open Set Sum
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (B : G.Sides) {x : V}

def terminal (v : V) : B.Links :=
  if h : v ∈ B.X then inl ⟨v,h⟩ else inr (inr ⟨v,(B.total v).resolve_left h⟩)

theorem entry_link {a : Node V} {w} (p : B.network.step w a (atV x)) (m : x ∈ B.X) :
    w = B.terminal x := by
  unfold terminal
  rw [dif_pos m]
  change B.network.ends w = (a,atV x) at p
  rcases w with u|e|v
  · exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj (congrArg Prod.snd p)))
  · exact (B.diff m (B.right e) (Sum.inr.inj (congrArg Prod.snd p)).symm).elim
  cases (show (stop : Node V) = atV x from congrArg Prod.snd p)

theorem exit_link {a : Node V} {w} (p : B.network.step w (atV x) a) (m : x ∉ B.X) :
    w = B.terminal x := by
  unfold terminal
  rw [dif_neg m]
  change B.network.ends w = (atV x,a) at p
  rcases w with u|e|v
  · cases (show (start : Node V) = atV x from congrArg Prod.fst p)
  · have t : B.L e = x := Sum.inr.inj (congrArg Prod.fst p)
    exact (m (t ▸ B.left e)).elim
  exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext (Sum.inr.inj (congrArg Prod.fst p)))

theorem terminal_mem (p : B.network.DirectedWalk start stop) (v : atV x ∈ p.vertices) :
    B.terminal x ∈ p.edges := by
  obtain ⟨l,r,_,_,a⟩ := p.split_at v
  rw [a,List.mem_append]
  by_cases m : x ∈ B.X
  · obtain ⟨w,i,b,_,z,t,d⟩ := l.leave (S := {atV x}ᶜ) (by simp [start,atV]) (by simp)
    have e := B.entry_link (show B.network.step w b (atV x) by
      rw [show atV x = z by simpa [eq_comm] using t];exact d) m
    exact .inl (e ▸ i)
  obtain ⟨w,i,z,t,b,_,d⟩ := r.leave (S := {atV x}) rfl (by simp [stop,atV])
  rw [show z = atV x from t] at d
  exact .inr (B.exit_link d m ▸ i)

theorem paths_to_matching {k} (p : Chain.EdgePaths B.network.step start stop k) :
    ∃ M, G.FreeEdges M ∧ M.ncard = k := by
  obtain ⟨L,rfl,d,a⟩ := p
  have h := (Chain.edge_family L a).mp d
  have j : stop ∉ B.first := by simp [first,stop,atV]
  choose f t using fun i => B.through (L.get i) (.inl rfl) j
  have eq {i u : Fin L.length} {x} (b : G.Inc (f i) x) (c : G.Inc (f u) x) : i = u := by
    have r := B.terminal_mem (L.get i) (t i x b)
    have s := B.terminal_mem (L.get u) (t u x c)
    have z := List.pairwise_iff_get.mp h
    exact le_antisymm (not_lt.mp (fun g => z u i g s r)) (not_lt.mp (fun g => z i u g r s))
  have q : Function.Injective f := fun i u g => eq (B.incL (f i)) (g.symm ▸ B.incL (f u))
  refine ⟨range f,?_,by rw [ncard_range_of_injective q,Nat.card_eq_fintype_card,Fintype.card_fin]⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ x m n
  exact congrArg f (eq m n)

def label : B.Links → V
  | inl x => x.val
  | inr (inl e) => B.L e
  | inr (inr y) => y.val

variable [Fintype B.Links] {S : Set (Node V)}

def boundaryCover (S : Set (Node V)) : Set V :=
  B.label '' (↑(Finset.univ.filter (B.network.Leaves S)) : Set B.Links)

theorem covers (a : start ∈ S) (b : stop ∉ S) : G.Hits (B.boundaryCover S) := by
  intro e
  obtain ⟨w,i,u,m,v,n,r⟩ := (B.route e).leave a b
  change B.network.ends w = (u,v) at r
  have l : B.network.Leaves S w := by simp [DGraph.Leaves,DGraph.tail,DGraph.head,r,m,n]
  refine ⟨_,⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,rfl⟩,?_⟩
  simp only [route,Chain.edges,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl
  · exact B.incL e
  · exact B.incL e
  exact B.incR e

theorem cover_bound (S : Set (Node V)) : (B.boundaryCover S).ncard ≤ B.network.outSize S := by
  refine (ncard_image_le (f := B.label)).trans_eq ?_
  rw [ncard_coe_finset,Finset.card_filter]
  rfl

end
end Xu.UGraph.Sides
