import XuGraph.Chapter07.ReplacementRegular

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

variable (P : Ports G W) (H : UGraph W F)

theorem inside (d : H.Connected) (x : V) (u v : W) :
    Relation.ReflTransGen (graph P H).Adj (x,u) (x,v) :=
  (d u v).lift (Prod.mk x) fun _ _ i => (adj P H _ _).mpr (.inl ⟨rfl,i⟩)

theorem from_edge (h : G.Adj x y) : ∃ u v, next P (x,u) = (y,v) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨b,rfl,rfl⟩ := (other_side P e).mp h
  exact ⟨_,_,reverse P e b⟩

theorem connected (c : G.Connected) (d : H.Connected) : (graph P H).Connected := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  have h := c x y
  induction h generalizing v with
  | refl => exact inside P H d _ _ _
  | @tail x y r a ih =>
    obtain ⟨i,j,t⟩ := from_edge P a
    exact ((ih i).tail ((adj P H _ _).mpr (.inr t))).trans (inside P H d _ j v)

theorem restricts (s : ∀ e, ¬G.Loop e) (x : V) :
    (graph P H).Adj (x,u) (x,v) ↔ H.Adj u v := by
  rw [adj]
  exact ⟨fun h => h.elim And.right (fun t => (external P s (x,u) (by rw [t])).elim),
    fun t => .inl ⟨rfl,t⟩⟩

theorem disjoint (s : ∀ e, ¬G.Loop e) (e : E) (x : V) (f : F) :
    (graph P H).ends (.inl e) ≠ (graph P H).ends (.inr (x,f)) := by
  intro h
  obtain ⟨i,j,_⟩ := (internal P H).mp h.symm
  apply s e
  rw [UGraph.Loop,original P e false]
  change s((P.pos (e,false)).1,(P.pos (e,true)).1).IsDiag
  rw [i,j]
  rfl

theorem simple (s : ∀ e, ¬G.Loop e) (t : H.Simple) : (graph P H).Simple := by
  constructor
  · rintro (e|⟨x,f⟩) h
    · change P.pos (e,false) = P.pos (e,true) at h
      exact Bool.false_ne_true (congrArg Prod.snd (P.pos.injective h))
    apply t.1 f
    change ((H.ends f).map (Prod.mk x)).IsDiag at h
    unfold UGraph.Loop
    generalize H.ends f = r at *
    induction r using Sym2.inductionOn with
    | _ i j => exact congrArg Prod.snd (show (x,i) = (x,j) from h)
  rintro (e|⟨x,f⟩) (a|⟨y,g⟩) h
  · obtain ⟨b,r,_⟩ := (across P H).mp h
    exact congrArg Sum.inl (congrArg Prod.fst (P.pos.injective r))
  · exact (disjoint P H s e y g h).elim
  · exact (disjoint P H s a x f h.symm).elim
  change (H.ends f).map (Prod.mk x) = (H.ends g).map (Prod.mk y) at h
  have r := congrArg (Sym2.map Prod.snd) h
  have eq : f = g := t.2 (by simpa [Sym2.map_map,Function.comp_def] using r)
  subst g
  generalize H.ends f = r at h
  induction r using Sym2.inductionOn with
  | _ i j =>
    simp only [Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at h
    grind

end Replacement

end
end Xu
