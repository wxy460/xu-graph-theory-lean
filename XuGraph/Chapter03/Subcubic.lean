import XuGraph.Chapter03.LiftClusters

namespace Xu.UGraph
open Set
universe u
variable {V W E F : Type*} {G : UGraph V E} {H : UGraph W F}

def Subcubic (G : UGraph V E) := ∀ x a b c d, G.Inc a x → G.Inc b x → G.Inc c x → G.Inc d x →
  a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

theorem Subcubic.via {x : V} (h : H.Subcubic) (y : W) (f : E → F)
    (a : ∀ e, G.Inc e x → H.Inc (f e) y)
    (j : ∀ e d, G.Inc e x → G.Inc d x → f e = f d → e = d)
    (e d b c : E) (i : G.Inc e x) (k : G.Inc d x) (l : G.Inc b x) (m : G.Inc c x) :
    e = d ∨ e = b ∨ e = c ∨ d = b ∨ d = c ∨ b = c := by
  have t := h y _ _ _ _ (a _ i) (a _ k) (a _ l) (a _ m)
  grind

theorem Preserves.inc {φ : V ↪ W} {j : E ↪ F} (p : G.Preserves H φ j)
    {v : V} {e : E} : G.Inc e v ↔ H.Inc (j e) (φ v) := by
  rw [Inc,Inc,← p e,Sym2.mem_map]
  exact ⟨fun m => ⟨v,m,rfl⟩,fun ⟨w,m,k⟩ => φ.injective k ▸ m⟩

theorem Preserves.subcubic {φ : V ↪ W} {j : E ↪ F} (p : G.Preserves H φ j)
    (h : H.Subcubic) : G.Subcubic :=
  fun x => h.via (φ x) j (fun _ m => p.inc.mp m) (fun _ _ _ _ m => j.injective m)

theorem Preserves.simple {φ : V ↪ W} {j : E ↪ F} (p : G.Preserves H φ j)
    (h : H.Simple) : G.Simple := by
  refine ⟨fun e a => h.1 (j e) ?_,fun e d k => j.injective (h.2 ?_)⟩
  · rw [Loop,← p]
    exact a.map
  rw [← p,← p,k]

theorem original_inc (G : UGraph V E) (S : Set E) (x : V) (d : Pieces S)
    (h : (G.subdivide S).Inc d (.inl x)) : G.Inc (Pieces.original d) x := by
  rw [Inc,← G.at_pair,Sym2.mem_iff]
  rcases d with d|⟨d,_|_⟩ <;> simp [Inc,subdivide,partStart,partFinish] at h
  · exact h
  · exact .inl h
  exact .inr h

theorem piece_inj (s : G.Simple) (S : Set E) (x : V) (e d : Pieces S)
    (a : (G.subdivide S).Inc e (.inl x)) (b : (G.subdivide S).Inc d (.inl x))
    (h : Pieces.original e = Pieces.original d) : e = d := by
  rcases e with e|⟨e,k⟩ <;> rcases d with d|⟨d,l⟩
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (e.property ((show d.val = e.val from h.symm) ▸ d.property)).elim
  · exact (d.property ((show e.val = d.val from h) ▸ e.property)).elim
  obtain rfl : e = d := Subtype.ext h
  have ne : G.startAt e.val ≠ G.finishAt e.val := fun q =>
    s.1 _ (by rw [Loop,← G.at_pair,Sym2.mk_isDiag_iff];exact q)
  cases k <;> cases l <;> simp [Inc,subdivide,partStart,partFinish] at a b ⊢ <;> grind

theorem mid_inc (G : UGraph V E) (S : Set E) (e : ↥S) (d : Pieces S)
    (h : (G.subdivide S).Inc d (.inr e)) :
    d = .inr (e,false) ∨ d = .inr (e,true) := by
  rcases d with d|⟨d,_|_⟩ <;> simp [Inc,subdivide,partStart,partFinish] at h ⊢ <;> exact h.symm

theorem Subcubic.subdivide (h : G.Subcubic) (s : G.Simple) (S : Set E) :
    (G.subdivide S).Subcubic := by
  rintro (x|e)
  · exact h.via x Pieces.original (G.original_inc S x) (piece_inj s S x)
  intro i j k m a b c _
  have := G.mid_inc S e i a
  have := G.mid_inc S e j b
  have := G.mid_inc S e k c
  grind

variable {A B C D : Type u} {K : UGraph A B} {L : UGraph C D}

theorem Subdivision.subcubic (q : K.Subdivision L) (s : K.Simple) (t : K.Subcubic) :
    L.Simple ∧ L.Subcubic := by
  induction q with
  | refl => exact ⟨s,t⟩
  | split _ S _ ih => exact ⟨subdivide_simple ih.1 S,ih.2.subdivide ih.1 S⟩
  | @iso _ _ _ _ M N _ i ih =>
    obtain ⟨d⟩ := i.symm
    have r : N.Preserves M d.vertex.toEmbedding d.edge.toEmbedding := fun e => (d.map_ends e).symm
    exact ⟨r.simple ih.1,r.subcubic ih.2⟩

theorem Subdivision.trans (q : K.Subdivision L) {I J : Type u} {N : UGraph I J}
    (p : L.Subdivision N) : K.Subdivision N := by
  induction p with
  | refl => exact q
  | split _ S n ih => exact .split ih S n
  | iso _ i ih => exact .iso ih i

theorem Subdivision.compose (q : K.Subdivision L) (m : G.ContainsSubdivision L) :
    G.ContainsSubdivision K :=
  let ⟨I,J,N,h,r⟩ := m
  ⟨I,J,N,q.trans h,r⟩

end Xu.UGraph
