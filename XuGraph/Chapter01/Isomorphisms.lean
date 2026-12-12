import XuGraph.Chapter01.Graphs
import Mathlib.Tactic.Choose

namespace Xu
variable {V W E F : Type*}

theorem lift_edges {A B : Type*} {a : E → A} {b : F → B} (p : A ≃ B)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : ∀ x, (∃ e, a e = x) ↔ ∃ f, b f = p x) :
    ∃ g : E ≃ F, ∀ e, b (g e) = p (a e) := by
  choose g hg using fun e => (h (a e)).mp ⟨e, rfl⟩
  have inj : Function.Injective g := by
    intro e f he
    apply ha
    apply p.injective
    rw [← hg, ← hg, he]
  have surj : Function.Surjective g := by
    intro f
    obtain ⟨e, he⟩ := (h (p.symm (b f))).mpr ⟨f, (p.apply_symm_apply _).symm⟩
    refine ⟨e, hb ?_⟩
    rw [hg, he, p.apply_symm_apply]
  exact ⟨Equiv.ofBijective g ⟨inj, surj⟩, hg⟩

def pairMap (p : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map p
  invFun := Sym2.map p.symm
  left_inv := by
    intro z
    induction z using Sym2.inductionOn with
    | _ x y => simp
  right_inv := by
    intro z
    induction z using Sym2.inductionOn with
    | _ x y => simp

theorem DGraph.iso_counts [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {G : DGraph V E} {H : DGraph W F} (h : G.Isomorphic H) :
    G.order = H.order ∧ G.size = H.size := by
  obtain ⟨p⟩ := h
  exact ⟨Fintype.card_congr p.vertex, Fintype.card_congr p.edge⟩

theorem UGraph.iso_counts [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {G : UGraph V E} {H : UGraph W F} (h : G.Isomorphic H) :
    G.order = H.order ∧ G.size = H.size := by
  obtain ⟨p⟩ := h
  exact ⟨Fintype.card_congr p.vertex, Fintype.card_congr p.edge⟩

theorem DGraph.Iso.arc {G : DGraph V E} {H : DGraph W F} (p : G.Iso H) (x y : V) :
    G.Arc x y ↔ H.Arc (p.vertex x) (p.vertex y) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨p.edge e, by rw [p.map_ends, tail, head, he]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨e, rfl⟩ := p.edge.surjective f
    rw [p.map_ends] at hf
    exact ⟨e, Prod.ext (p.vertex.injective (Prod.mk.inj hf).1)
      (p.vertex.injective (Prod.mk.inj hf).2)⟩

theorem UGraph.Iso.adj {G : UGraph V E} {H : UGraph W F} (p : G.Iso H) (x y : V) :
    G.Adj x y ↔ H.Adj (p.vertex x) (p.vertex y) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨p.edge e, by rw [p.map_ends, he, Sym2.map_mk]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨e, rfl⟩ := p.edge.surjective f
    rw [p.map_ends] at hf
    exact ⟨e, Sym2.map.injective p.vertex.injective hf⟩

theorem DGraph.iso_iff {G : DGraph V E} {H : DGraph W F}
    (hg : Function.Injective G.ends) (hh : Function.Injective H.ends) :
    G.Isomorphic H ↔ ∃ p : V ≃ W, ∀ x y, G.Arc x y ↔ H.Arc (p x) (p y) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.vertex, p.arc⟩
  · rintro ⟨p, hp⟩
    obtain ⟨g, h⟩ := lift_edges (Equiv.prodCongr p p) hg hh (fun ⟨x, y⟩ => hp x y)
    exact ⟨⟨p, g, h⟩⟩

theorem UGraph.iso_iff {G : UGraph V E} {H : UGraph W F}
    (hg : Function.Injective G.ends) (hh : Function.Injective H.ends) :
    G.Isomorphic H ↔ ∃ p : V ≃ W, ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.vertex, p.adj⟩
  · rintro ⟨p, hp⟩
    obtain ⟨g, h⟩ := lift_edges (pairMap p) hg hh
      (fun z => Sym2.inductionOn z (fun x y => hp x y))
    exact ⟨⟨p, g, h⟩⟩

def singleArc (x y : Bool) : DGraph Bool Unit := ⟨inferInstance, fun _ => (x, y)⟩

theorem counts_not_sufficient :
    let D := singleArc false false
    let H := singleArc false true
    D.order = H.order ∧ D.size = H.size ∧ ¬ D.Isomorphic H ∧
    D.underlying.order = H.underlying.order ∧ D.underlying.size = H.underlying.size ∧
    ¬ D.underlying.Isomorphic H.underlying := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
  · rintro ⟨p⟩
    have h : (false, true) = (p.vertex false, p.vertex false) := p.map_ends ()
    exact Bool.false_ne_true ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
  · rintro ⟨p⟩
    have h : s(false, true) = s(p.vertex false, p.vertex false) := p.map_ends ()
    have : Sym2.IsDiag s(false, true) := h.symm ▸ (show Sym2.IsDiag s(p.vertex false, p.vertex false) from rfl)
    exact Bool.false_ne_true this

def swapArc : (singleArc false true).Iso (singleArc true false) where
  vertex := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  edge := Equiv.refl _
  map_ends _ := rfl

def swapEdge : (singleArc false false).underlying.Iso (singleArc true true).underlying where
  vertex := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  edge := Equiv.refl _
  map_ends _ := rfl

theorem parallel_arcs :
    let D : DGraph Bool Bool := ⟨inferInstance, fun _ => (false, true)⟩
    let H := singleArc false true
    (∀ x y, D.Arc x y ↔ H.Arc x y) ∧ ¬ D.Isomorphic H := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro ⟨_, he⟩
    exact ⟨(), he⟩
  · rintro ⟨_, he⟩
    exact ⟨false, he⟩
  · have he : Fintype.card Bool = Fintype.card Unit := (DGraph.iso_counts h).2
    simp at he

end Xu
