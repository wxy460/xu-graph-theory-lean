import XuGraph.Chapter03.TwoLinks

namespace Xu.UGraph
open Set
variable {V E W F Y I : Type*} {G : UGraph V E} {H : UGraph W F} {K : UGraph Y I}
  {x y : V} {a b : W}

theorem linked_inl (H : UGraph W F) (x y : V) (a b : W) {u v : V} (h : G.Adj u v) :
    (G.linkedPair H x y a b).Adj (.inl u) (.inl v) := by
  obtain ⟨e,h⟩ := h
  exact ⟨some (some (.inl e)),congrArg (Sym2.map Sum.inl) h⟩

theorem linked_inr (G : UGraph V E) (x y : V) (a b : W) {u v : W} (h : H.Adj u v) :
    (G.linkedPair H x y a b).Adj (.inr u) (.inr v) := by
  obtain ⟨e,h⟩ := h
  exact ⟨some (some (.inr e)),congrArg (Sym2.map Sum.inr) h⟩

theorem linked_cross (G : UGraph V E) (H : UGraph W F) {u : V} {v : W}
    (h : u = x ∧ v = a ∨ u = y ∧ v = b) :
    (G.linkedPair H x y a b).Adj (.inl u) (.inr v) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨some none,rfl⟩
  exact ⟨none,rfl⟩

variable [Finite V] [Finite E] [Finite W] [Finite F] [Finite Y] [Finite I]

theorem Planar.from_fibers (p : G.Planar) (f : V → W) (v : Function.Surjective f)
    (k : ∀ u w, f u = f w → u = w ∨ G.Adj u w)
    (m : ∀ i j, i ≠ j → H.Adj i j → ∃ u w, G.Adj u w ∧ f u = i ∧ f w = j) :
    H.Planar := by
  letI := Fintype.ofFinite W
  letI := Fintype.ofFinite F
  apply planar_iff_simple_parts.mpr
  intro D L _ s j
  let B := fun a => {t | f t = a}
  have b : G.MinorModel L B := by
    refine ⟨v,?_,fun {i j u} a b => Eq.trans (Eq.symm a) b,?_⟩
    · intro i P h u c w d
      rcases k u w (Eq.trans c (Eq.symm d)) with rfl|t
      · exact id
      exact (h _ c _ d t).mp
    intro r t u
    obtain ⟨l,g,a,i,z⟩ := m r t (distinct_adj s u) (j.adj u)
    exact ⟨l,i,g,z,a⟩
  exact p.minor (b.minor s)

def Within (G : UGraph V E) (f : V → Y) (i j : Y) :=
  ∃ u v, G.Adj u v ∧ f u = i ∧ f v = j

theorem Planar.paste {R : G.PlaneGraph} {T : H.PlaneGraph} (h : R.share x y) (j : T.share a b)
    (φ : V ↪ Y) (ψ : W ↪ Y)
    (v : ∀ i, i ∈ range φ ∨ i ∈ range ψ)
    (o : ∀ u w, φ u = ψ w → u = x ∧ w = a ∨ u = y ∧ w = b)
    (m : ∀ i l, i ≠ l → K.Adj i l → G.Within φ i l ∨ H.Within ψ i l) : K.Planar := by
  apply (linkedPair_planar h j).from_fibers (Sum.elim φ ψ)
  · intro i
    rcases v i with ⟨u,q⟩|⟨u,q⟩
    · exact ⟨.inl u,q⟩
    exact ⟨.inr u,q⟩
  · rintro (u|u) (w|w) e
    · exact .inl (congrArg _ (φ.injective e))
    · exact .inr (G.linked_cross H (o _ _ e))
    · exact .inr ((G.linkedPair H x y a b).adj_symm (G.linked_cross H (o _ _ e.symm)))
    exact .inl (congrArg _ (ψ.injective e))
  intro i l n t
  rcases m i l n t with ⟨u,w,d,g,r⟩|⟨u,w,d,g,r⟩
  · exact ⟨.inl u,.inl w,linked_inl H _ _ _ _ d,g,r⟩
  exact ⟨.inr u,.inr w,linked_inr G _ _ _ _ d,g,r⟩

theorem Planar.paste_edge (h : G.Planar) (j : H.Planar) (l : x = y ∨ G.Adj x y)
    (r : a = b ∨ H.Adj a b) (φ : V ↪ Y) (ψ : W ↪ Y)
    (v : ∀ i, i ∈ range φ ∨ i ∈ range ψ)
    (o : ∀ u w, φ u = ψ w → u = x ∧ w = a ∨ u = y ∧ w = b)
    (m : ∀ i t, i ≠ t → K.Adj i t → G.Within φ i t ∨ H.Within ψ i t) : K.Planar := by
  obtain ⟨R⟩ := h
  obtain ⟨T⟩ := j
  have s : R.share x y := by
    rcases l with rfl|l
    · obtain ⟨U,g⟩ := R.touches_some x
      exact ⟨U,g,g⟩
    exact R.share_of_adj l
  have t : T.share a b := by
    rcases r with rfl|r
    · obtain ⟨U,g⟩ := T.touches_some a
      exact ⟨U,g,g⟩
    exact T.share_of_adj r
  exact Planar.paste s t φ ψ v o m

end Xu.UGraph
