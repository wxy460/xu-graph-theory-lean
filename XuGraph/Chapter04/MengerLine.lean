import XuGraph.Chapter04.FlippedArcs
import XuGraph.Chapter04.VertexMenger
import XuGraph.Chapter01.LineDistance

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) {x y : V}

theorem direct_inner [Fintype V] [Fintype E] (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.InnerPaths D.step x y (Chain.kappa D.step x y) := by
  apply D.split_packing d n
  apply (D.splitBetween x y).direct_paths (by simpa using d)
  exact fun S i j => (D.split_hit n i j).lower.trans (D.split_size S)

theorem direct_vertex_menger [Fintype V] [Fintype E] (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.zeta D.step x y = Chain.kappa D.step x y := by
  obtain ⟨S,m,u⟩ := Chain.min_separator (R := D.step)
    (Chain.separator_exists d (fun e a => n ⟨e,a⟩))
  exact (D.direct_inner d n).best fun _ p => (p.bound m.1).trans u.le

def terminals (x y : V) : DGraph (V ⊕ Bool) (E ⊕ Bool) where
  vertices := ⟨.inr false⟩
  ends
    | .inl e => (.inl (D.tail e),.inl (D.head e))
    | .inr false => (.inr false,.inl x)
    | .inr true => (.inl y,.inr true)

abbrev transit (x y : V) := (D.terminals x y).line

theorem terminals_apart (d : x ≠ y) : ¬ (D.transit x y).Arc (.inr false) (.inr true) :=
  fun h => d (Sum.inl.inj ((D.terminals x y).line_arc.mp h))

theorem transit_walk {a b : E ⊕ Bool} (p : (D.transit x y).DirectedWalk a b)
    (endAt : b = .inr true) {r : V} (startAt : (D.terminals x y).head a = .inl r) :
    ∃ q : D.DirectedWalk r y, ∀ e ∈ q.edges, Sum.inl e ∈ p.vertices := by
  induction p generalizing r with
  | nil a =>
    subst a
    exact nomatch (show (Sum.inr true : V ⊕ Bool) = .inl r from startAt)
  | @cons a c b u h p ih =>
    have v := startAt.symm.trans ((D.terminals x y).line_arc.mp ⟨u,h⟩)
    match c with
    | .inr false => exact nomatch (show (Sum.inl r : V ⊕ Bool) = .inr false from v)
    | .inr true =>
      obtain rfl : r = y := Sum.inl.inj v
      exact ⟨.nil _,fun _ m => nomatch m⟩
    | .inl e =>
      have t : r = D.tail e := Sum.inl.inj v
      obtain ⟨q,z⟩ := ih endAt (r := D.head e) rfl
      refine ⟨.cons e (by rw [t];rfl) q,fun f m => List.mem_cons_of_mem _ ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact p.start_mem
      exact z f m

theorem transit_path (p : (D.transit x y).DirectedWalk (.inr false) (.inr true)) :
    ∃ q : D.DirectedWalk x y, q.Path ∧ ∀ e ∈ q.edges, Sum.inl e ∈ p.vertices := by
  obtain ⟨w,h⟩ := D.transit_walk p rfl (r := x) rfl
  obtain ⟨q,a,_,m⟩ := w.erase_repetitions
  exact ⟨q,q.simple_path D.compatible a,fun e i => h e (m.subset i)⟩

theorem transit_edges {k : ℕ}
    (h : Chain.InnerPaths (D.transit x y).step (.inr false) (.inr true) k) :
    Chain.EdgePaths D.step x y k := by
  obtain ⟨L,rfl,_,m,_⟩ := h
  choose g a t using fun p => D.transit_path (x := x) (y := y) p
  have f : ∀ q ∈ L.map g, q.Path := by
    intro q i
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp i
    exact a p
  refine ⟨L.map g,List.length_map g,(Chain.edge_family _ f).mpr
    (List.pairwise_map.mpr (m.imp ?_)),f⟩
  intro p q u e i j
  exact nomatch (u (.inl e) (t p e i) (t q e j))

theorem into_transit {r s : V} (p : D.DirectedWalk r s) (a b : E ⊕ Bool)
    (i : (D.terminals x y).head a = .inl r) (j : (D.terminals x y).tail b = .inl s) :
    ∃ q : (D.transit x y).DirectedWalk a b,
      ∀ v ∈ q.vertices, v = a ∨ v = b ∨ ∃ e ∈ p.edges, v = Sum.inl e := by
  induction p generalizing a with
  | nil =>
    obtain ⟨e,t⟩ := (D.terminals x y).line_arc.mpr (i.trans j.symm)
    exact ⟨.cons e t (.nil _),by simp [Chain.vertices]⟩
  | @cons r w s e h p ih =>
    have u : (D.terminals x y).tail (.inl e) = .inl r :=
      congrArg Sum.inl (congrArg Prod.fst h)
    obtain ⟨z,hz⟩ := (D.terminals x y).line_arc.mpr (i.trans u.symm)
    obtain ⟨q,m⟩ := ih (.inl e) (congrArg Sum.inl (congrArg Prod.snd h)) j
    refine ⟨.cons z hz q,fun v l => ?_⟩
    rcases List.mem_cons.mp l with rfl|l
    · exact Or.inl rfl
    rcases m v l with rfl|rfl|⟨g,n,rfl⟩
    · exact .inr (.inr ⟨_,List.mem_cons_self,rfl⟩)
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨_,List.mem_cons_of_mem _ n,rfl⟩)

variable [Fintype E]

theorem transit_cut {S : Finset (E ⊕ Bool)}
    (h : Chain.Separator (D.transit x y).step (.inr false) (.inr true) S) :
    ∃ T : Set V, x ∈ T ∧ y ∉ T ∧ D.outSize T ≤ S.card := by
  have u : ¬ D.Via (fun e => Sum.inl e ∉ S) x y := by
    intro bad
    obtain ⟨p,m⟩ := (D.via_walk _).mp bad
    obtain ⟨q,t⟩ := D.into_transit (x := x) (y := y) p (.inr false) (.inr true) rfl rfl
    obtain ⟨v,j,k⟩ := h.2.2 q
    rcases t v j with rfl|rfl|⟨e,i,rfl⟩
    · exact h.1 k
    · exact h.2.1 k
    exact m e i k
  rw [D.via_cut] at u
  push Not at u
  obtain ⟨T,i,j,b⟩ := u
  refine ⟨T,i,j,?_⟩
  rw [outSize,← card_filter]
  apply card_le_card_of_injOn (Sum.inl : E → E ⊕ Bool)
  · exact fun e m => by_contra fun g => b e g (mem_filter.mp m).2
  exact fun _ _ _ _ z => Sum.inl.inj z

theorem via_vertex (d : x ≠ y)
    (result : Chain.InnerPaths (D.transit x y).step (.inr false) (.inr true)
      (Chain.kappa (D.transit x y).step (.inr false) (.inr true))) :
    Chain.EdgePaths D.step x y (D.localEdge x y) := by
  obtain ⟨S,t,r⟩ := Chain.min_separator (R := (D.transit x y).step)
    (Chain.separator_exists (x := .inr false) (y := .inr true) (by simp)
      (fun e h => D.terminals_apart d ⟨e,h⟩))
  obtain ⟨T,i,j,w⟩ := D.transit_cut t.1
  have z : D.localEdge x y ≤ D.outSize T :=
    Nat.sInf_le (s := {k | ∃ Q, x ∈ Q ∧ y ∉ Q ∧ D.outSize Q = k}) ⟨T,i,j,rfl⟩
  exact (D.transit_edges result).mono (z.trans (w.trans r.le))

theorem line_reduction [Fintype V] (d : x ≠ y) :
    Chain.eta D.step x y = Chain.zeta (D.transit x y).step (.inr false) (.inr true) ∧
    Chain.kappa (D.transit x y).step (.inr false) (.inr true) = D.localEdge x y := by
  have r := (D.transit x y).vertex_realize (by simp) (D.terminals_apart d)
  obtain ⟨S,t,u⟩ := Chain.min_separator (R := (D.transit x y).step)
    (Chain.separator_exists (x := .inr false) (y := .inr true) (by simp)
      (fun e h => D.terminals_apart d ⟨e,h⟩))
  obtain ⟨T,i,j,w⟩ := D.transit_cut t.1
  have z := le_antisymm (D.packing_le_local d (D.transit_edges r))
    ((D.localEdge_le i j).trans (w.trans u.le))
  rw [D.direct_edge_menger d,(D.transit x y).vertex_menger (by simp) (D.terminals_apart d),z]
  exact ⟨rfl,rfl⟩

end Xu.DGraph
