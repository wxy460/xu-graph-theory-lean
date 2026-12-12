import XuGraph.Chapter02.SpanningForests
import XuGraph.Chapter01.Converse

namespace Xu
open Finset

variable {V E : Type*}

namespace Chain
variable (R : E → V → V → Prop)

abbrev restricted (F : Finset E) := fun e : F => R e.val

theorem restricted_distance (F : Finset E) (x y : V) :
    distance R x y ≤ distance (restricted R F) x y := by
  apply le_iInf
  intro p
  obtain ⟨q,_,e⟩ := p.map_vertices (T := R) id (fun e _ _ h => ⟨e.val,h⟩)
  rw [← e]
  exact q.distance_le

theorem distance_forest [Fintype V] (x : V) (all : ∀ y, Nonempty (Chain R y x)) :
    ∃ F : Finset E, F.card + 1 ≤ Fintype.card V ∧
      ∀ y, distance (restricted R F) y x = distance R y x := by
  classical
  choose p eq using fun y => realized (all y)
  let d : V → ℕ := fun y => (p y).length
  have len (y : V) : (d y : ℕ∞) = distance R y x := eq y
  have first (y : {v // v ≠ x}) : ∃ e z, R e y.val z ∧ d z < d y.val := by
    obtain ⟨v,ne⟩ := y
    have h : ∃ q : Chain R v x, q.length = d v := ⟨p v,rfl⟩
    obtain ⟨q,l⟩ := h
    cases q with
    | nil => exact (ne rfl).elim
    | @cons _ z _ e a q =>
      change q.length+1 = d v at l
      have le := ENat.coe_le_coe.mp ((len z).trans_le q.distance_le)
      exact ⟨e,z,a,show d z < d v by omega⟩
  choose edge parent step down using first
  let F := univ.image edge
  have bound : F.card ≤ Fintype.card V-1 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_subtype_compl (fun v => v = x)]
    simp
  haveI : Nonempty V := ⟨x⟩
  have pos := Fintype.card_pos (α := V)
  refine ⟨F,by omega,fun y => le_antisymm ?_ (restricted_distance R F y x)⟩
  rw [← len]
  suffices ∀ k : ℕ, ∀ v : V, d v = k → distance (restricted R F) v x ≤ k from this _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v h
    by_cases e : v = x
    · subst v
      rw [distance_self]
      exact bot_le
    let u : {w // w ≠ x} := ⟨v,e⟩
    have lt : d (parent u) < k := h ▸ down u
    obtain ⟨q,l⟩ := distance_le_iff.mp (ih _ lt (parent u) rfl)
    let a : F := ⟨edge u,mem_image_of_mem edge (mem_univ u)⟩
    exact distance_le_iff.mpr ⟨.cons a (step u) q,Nat.succ_le_of_lt (l.trans_lt lt)⟩

end Chain

namespace UGraph
variable (G : UGraph V E) {F : Finset E}

structure RootedTree (G : UGraph V E) where
  tree : G.Tree
  root : V

def rootAt (t : G.Tree) (x : V) : G.RootedTree := ⟨t,x⟩

noncomputable def power (k : ℕ) : SimpleGraph V where
  Adj x y := 0 < G.distance x y ∧ G.distance x y ≤ k
  symm := by
    intro x y h
    rw [G.distance_symm y x]
    exact h
  loopless := ⟨fun x h => (lt_irrefl 0) (show (0 : ℕ∞) < 0 by
    simpa only [UGraph.distance,Chain.distance_self] using h.1)⟩

theorem small_span [Fintype V] (c : (G.onEdges F).Connected) (le : F.card + 1 ≤ G.order) :
    G.SpanningTree F := by
  have ge := (G.onEdges F).component_lower
  rw [(G.onEdges F).connected_iff_one.mp c,size,Fintype.card_coe] at ge
  apply (G.onEdges F).tree_size.mpr
  rw [size,Fintype.card_coe]
  exact ⟨c,le_antisymm le ge⟩

theorem distance_tree [Fintype V] (h : G.Connected) (x : V) :
    ∃ F, G.SpanningTree F ∧ ∀ y, (G.onEdges F).distance x y = G.distance x y := by
  obtain ⟨F,le,eq⟩ := Chain.distance_forest G.step x
    (fun y => Chain.of_reach (h y x))
  have reach (y) : (G.onEdges F).related.r y x := by
    have ne := Chain.distance_finite.mpr (Chain.of_reach (R := G.step) (h y x))
    obtain ⟨q⟩ := Chain.distance_finite.mp ((eq y).symm ▸ ne :
      Chain.distance (Chain.restricted G.step F) y x ≠ ⊤)
    exact q.reach
  refine ⟨F,G.small_span (fun u v => (G.onEdges F).related.trans (reach u)
    ((G.onEdges F).related.symm (reach v))) le,fun y => ?_⟩
  rw [(G.onEdges F).distance_symm,G.distance_symm x y]
  exact eq y

theorem rooted_cut [Fintype E] (x : V) :
    (∃ F, G.SpanningTree F) ↔
      ∀ S : Set V, x ∈ S → Sᶜ.Nonempty → (G.cut S).Nonempty := by
  rw [G.spanning_tree_iff]
  constructor
  · rintro h S m ⟨y,hy⟩
    exact (G.reach_iff_cut _ _).mp (h x y) S m hy
  intro h
  have r (v) : G.related.r x v := (G.reach_iff_cut _ _).mpr fun S a b => h S a ⟨v,b⟩
  exact fun u v => G.related.trans (G.related.symm (r u)) (r v)

end UGraph

namespace DGraph
variable (D : DGraph V E)

def onEdges (F : Finset E) : DGraph V F := ⟨D.vertices,fun i => D.ends i.val⟩

def OutTree (x : V) := D.Tree ∧ ∀ y, D.Reaches x y
def InTree (x : V) := D.Tree ∧ ∀ y, D.Reaches y x
def Arborescence (x : V) := D.OutTree x ∨ D.InTree x
def RootedTree (x : V) := D.Arborescence x

def SpanningTree (F : Finset E) := D.underlying.SpanningTree F
def SpanningForest (F : Finset E) := D.underlying.SpanningForest F

def SpanningOutTree (x : V) (F : Finset E) := (D.onEdges F).OutTree x
def SpanningInTree (x : V) (F : Finset E) := (D.onEdges F).InTree x

theorem in_distance_tree [Fintype V] (x : V) (all : ∀ y, D.Reaches y x) :
    ∃ F, D.SpanningInTree x F ∧ ∀ y, (D.onEdges F).distance y x = D.distance y x := by
  obtain ⟨F,le,eq⟩ := Chain.distance_forest D.step x (fun y => Chain.of_reach (all y))
  have reach (y) : (D.onEdges F).Reaches y x := by
    have ne := Chain.distance_finite.mpr (Chain.of_reach (R := D.step) (all y))
    obtain ⟨q⟩ := Chain.distance_finite.mp ((eq y).symm ▸ ne :
      Chain.distance (Chain.restricted D.step F) y x ≠ ⊤)
    exact q.reach
  have r (y) : (D.onEdges F).related.r y x :=
    Relation.ReflTransGen.mono (r := (D.onEdges F).Arc) (p := (D.onEdges F).Adj)
      (fun _ _ a => Or.inl a) (reach y)
  have conn : (D.onEdges F).Connected := fun u v =>
    (D.onEdges F).related.trans (r u) ((D.onEdges F).related.symm (r v))
  have tree : D.underlying.SpanningTree F :=
    D.underlying.small_span ((D.onEdges F).connected_underlying.mp conn) le
  exact ⟨F,⟨tree,reach⟩,eq⟩

theorem reverse_reaches (x y : V) : D.reverse.Reaches x y ↔ D.Reaches y x := by
  constructor
  · intro h
    obtain ⟨p⟩ := Chain.of_reach (R := D.reverse.step) h
    exact (p.reverseInto (S := D.step) (fun _ _ _ r => D.reverse_step.mp r)).reach
  intro h
  obtain ⟨p⟩ := Chain.of_reach (R := D.step) h
  exact (p.reverseInto (S := D.reverse.step) (fun _ _ _ r => D.reverse_step.mpr r)).reach

theorem out_distance_tree [Fintype V] (x : V) (all : ∀ y, D.Reaches x y) :
    ∃ F, D.SpanningOutTree x F ∧ ∀ y, (D.onEdges F).distance x y = D.distance x y := by
  obtain ⟨F,⟨tree,r⟩,eq⟩ := D.reverse.in_distance_tree x
    (fun y => (D.reverse_reaches y x).mpr (all y))
  have same : (D.onEdges F).reverse.underlying = (D.onEdges F).underlying := by
    unfold underlying
    congr 1
    exact funext fun _ => Sym2.eq_swap
  refine ⟨F,⟨?_,fun y => ((D.onEdges F).reverse_reaches y x).mp (r y)⟩,fun y => ?_⟩
  · unfold Tree
    rw [← same]
    exact tree
  rw [← (D.onEdges F).reverse_distance,← D.reverse_distance]
  exact eq y

theorem reach_of_onEdges {F : Finset E} {x y : V} (p : (D.onEdges F).Reaches x y) :
    D.Reaches x y := Relation.ReflTransGen.mono (r := (D.onEdges F).Arc) (p := D.Arc)
      (fun _ _ ⟨e,h⟩ => ⟨e.val,h⟩) p

theorem spanning_out_iff [Fintype V] (x : V) :
    (∃ F, D.SpanningOutTree x F) ↔ ∀ y, D.Reaches x y := by
  constructor
  · rintro ⟨F,_,r⟩ y
    exact D.reach_of_onEdges (r y)
  intro h
  obtain ⟨F,t,_⟩ := D.out_distance_tree x h
  exact ⟨F,t⟩

theorem spanning_in_iff [Fintype V] (x : V) :
    (∃ F, D.SpanningInTree x F) ↔ ∀ y, D.Reaches y x := by
  constructor
  · rintro ⟨F,_,r⟩ y
    exact D.reach_of_onEdges (r y)
  intro h
  obtain ⟨F,t,_⟩ := D.in_distance_tree x h
  exact ⟨F,t⟩

theorem spanning_out_cut [Fintype V] (x : V) :
    (∃ F, D.SpanningOutTree x F) ↔
      ∀ S : Set V, x ∈ S → Sᶜ.Nonempty → (D.outCut S).Nonempty := by
  rw [D.spanning_out_iff]
  constructor
  · rintro r S m ⟨y,hy⟩
    exact (D.reach_iff_cut _ _).mp (r y) S m hy
  exact fun h y => (D.reach_iff_cut _ _).mpr fun S a b => h S a ⟨y,b⟩

theorem spanning_in_cut [Fintype V] (x : V) :
    (∃ F, D.SpanningInTree x F) ↔
      ∀ S : Set V, x ∈ S → Sᶜ.Nonempty → (D.inCut S).Nonempty := by
  have eq (S : Set V) : D.reverse.outCut S = D.inCut S := by
    ext e
    exact and_comm
  simp only [spanning_in_iff, ← eq, ← D.reverse.spanning_out_cut, spanning_out_iff,
    reverse_reaches]

theorem strong_rooted [Fintype V] (h : D.Strong) (x : V) :
    (∃ F, D.SpanningOutTree x F) ∧ ∃ F, D.SpanningInTree x F :=
  ⟨(D.spanning_out_iff x).mpr (h x),(D.spanning_in_iff x).mpr (fun y => h y x)⟩

end DGraph
end Xu
