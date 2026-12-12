import XuGraph.Chapter01.Chains
import XuGraph.Chapter01.Cuts

namespace Xu
variable {V E : Type*}

theorem quotient_one (r : Setoid V) (ne : Nonempty V) :
    Nat.card (Quotient r) = 1 ↔ ∀ x y, r.r x y := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h,_⟩ x y
    exact Quotient.exact (h.elim (Quotient.mk r x) (Quotient.mk r y))
  · intro h
    refine ⟨⟨fun a b => Quotient.inductionOn₂ a b ?_⟩,ne.map (Quotient.mk r)⟩
    exact fun x y => Quotient.sound (h x y)

namespace UGraph
variable (G : UGraph V E)

def related : Setoid V where
  r := Relation.ReflTransGen G.Adj
  iseqv := ⟨fun _ => .refl,fun a => Relation.ReflTransGen.symmetric (r := G.Adj) (fun _ _ h => G.adj_symm h) a,
    fun a b => a.trans b⟩

def component (x : V) : Subgraph G.Inc :=
  Subgraph.induced G.Inc {y | G.related.r x y} ⟨x,.refl⟩

noncomputable def components := Nat.card (Quotient G.related)

def Disconnected := ¬G.Connected

theorem connected_iff_one : G.Connected ↔ G.components = 1 :=
  (quotient_one G.related G.vertices).symm

theorem reach_iff_cut (x y : V) :
    Relation.ReflTransGen G.Adj x y ↔ ∀ S : Set V, x ∈ S → y ∉ S → (G.cut S).Nonempty := by
  constructor
  · intro p S hx hy
    by_contra none
    apply hy
    clear hy
    induction p with
    | refl => exact hx
    | @tail a b _ step ih =>
      obtain ⟨e,r⟩ := step
      by_contra hb
      exact none ⟨e,a,ih,b,hb,r⟩
  · intro h
    by_contra hy
    obtain ⟨e,a,ha,b,hb,eq⟩ := h {z | Relation.ReflTransGen G.Adj x z} .refl hy
    exact hb (Relation.ReflTransGen.tail ha ⟨e,eq⟩)

theorem connected_iff_cut :
    G.Connected ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → (G.cut S).Nonempty := by
  constructor
  · rintro h S ⟨x,hx⟩ ⟨y,hy⟩
    exact (G.reach_iff_cut x y).mp (h x y) S hx hy
  · intro h x y
    exact (G.reach_iff_cut x y).mpr fun S hx hy => h S ⟨x,hx⟩ ⟨y,hy⟩

end UGraph

namespace DGraph
variable (D : DGraph V E)

def related : Setoid V where
  r := Relation.ReflTransGen D.Adj
  iseqv := ⟨fun _ => .refl,fun a => Relation.ReflTransGen.symmetric (r := D.Adj) (fun _ _ h => Or.symm h) a,
    fun a b => a.trans b⟩

def strongRel : Setoid V where
  r x y := D.Reaches x y ∧ D.Reaches y x
  iseqv := ⟨fun _ => ⟨.refl,.refl⟩, fun h => h.symm,
    fun a b => ⟨a.1.trans b.1,b.2.trans a.2⟩⟩

def component (x : V) : Subgraph D.Inc :=
  Subgraph.induced D.Inc {y | D.related.r x y} ⟨x,.refl⟩

def strongComponent (x : V) : Subgraph D.Inc :=
  Subgraph.induced D.Inc {y | D.strongRel.r x y} ⟨x, .refl, .refl⟩

noncomputable def components := Nat.card (Quotient D.related)

noncomputable def strongComponents := Nat.card (Quotient D.strongRel)

def Disconnected := ¬D.Connected

theorem connected_iff_one : D.Connected ↔ D.components = 1 :=
  (quotient_one D.related D.vertices).symm

theorem strong_iff_one : D.Strong ↔ D.strongComponents = 1 :=
  (show D.Strong ↔ ∀ x y, D.strongRel.r x y from
    ⟨fun h x y => ⟨h x y,h y x⟩,fun h x y => (h x y).1⟩).trans
    (quotient_one D.strongRel D.vertices).symm

theorem connected_underlying : D.Connected ↔ D.underlying.Connected := by
  unfold Connected UGraph.Connected
  rw [show D.underlying.Adj = D.Adj from funext fun x => funext fun y =>
    propext (D.underlying_adj x y)]

theorem strong_connected (h : D.Strong) : D.Connected :=
  fun x y => Relation.ReflTransGen.mono (fun _ _ a => Or.inl a) (h x y)

theorem underlying_cut (S : Set V) : D.underlying.cut S = D.across S Sᶜ := by
  ext e
  constructor
  · rintro ⟨x,hx,y,hy,eq⟩
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a.symm ▸ hx,b.symm ▸ hy⟩
    · exact .inr ⟨a.symm ▸ hy,b.symm ▸ hx⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨_,a,_,b,rfl⟩
    · exact ⟨_,b,_,a,Sym2.eq_swap ..⟩

theorem connected_iff_cut :
    D.Connected ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → (D.across S Sᶜ).Nonempty := by
  simp_rw [connected_underlying, UGraph.connected_iff_cut, underlying_cut]

theorem strong_iff_cuts :
    D.Strong ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (D.outCut S).Nonempty ∧ (D.inCut S).Nonempty := by
  rw [strong_iff_cut]
  constructor
  · intro h S hs ht
    obtain ⟨e,a,b⟩ := h Sᶜ ht (by rwa [compl_compl])
    exact ⟨h S hs ht,e,a,not_not.mp b⟩
  · exact fun h S hs ht => (h S hs ht).1

open Finset
variable [Fintype E]

theorem out_pos (S : Set V) : 0 < D.outSize S ↔ (D.outCut S).Nonempty := by
  classical
  rw [outSize, ← card_filter, card_pos]
  simp [Finset.Nonempty,Set.Nonempty,outCut]

theorem in_pos (S : Set V) : 0 < D.inSize S ↔ (D.inCut S).Nonempty := by
  classical
  rw [inSize, ← card_filter, card_pos]
  simp [Finset.Nonempty,Set.Nonempty,inCut]

theorem balanced_strong [Fintype V] [DecidableEq V] (h : D.Balanced) :
    D.Strong ↔ D.Connected := by
  refine ⟨D.strong_connected, fun c => D.strong_iff_cut.mpr ?_⟩
  intro S hs ht
  obtain ⟨e,out|inc⟩ := D.connected_iff_cut.mp c S hs ht
  · exact ⟨e,out⟩
  rw [← out_pos, D.balanced_iff.mp h S hs, in_pos]
  exact ⟨e,inc⟩

end DGraph
end Xu
