import XuGraph.Chapter07.Lexicographic
import XuGraph.Chapter07.ReplacementTetrahedron

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace LexProduct

theorem disjoint (s : ∀ e, ¬G.Loop e) (H : UGraph W F) (e : E) (i j : W) (x : V) (f : F) :
    (graph G H).ends (.inl (e,i,j)) ≠ (graph G H).ends (.inr (x,f)) := by
  intro h
  obtain ⟨l,r,_⟩ := (inside G H ((G.ends e).out.1,i) ((G.ends e).out.2,j) x f).mp h.symm
  apply s e
  unfold UGraph.Loop
  exact (congrArg Sym2.IsDiag (G.ends e).out_eq).mp (l.trans r.symm)

theorem simple (s : G.Simple) (t : H.Simple) : (graph G H).Simple := by
  constructor
  · rintro (⟨e,i,j⟩|⟨x,f⟩) h
    · change ((G.ends e).out.1,i) = ((G.ends e).out.2,j) at h
      apply s.1 e
      exact (congrArg Sym2.IsDiag (G.ends e).out_eq).mp (congrArg Prod.fst h)
    apply t.1 f
    change ((H.ends f).map (Prod.mk x)).IsDiag at h
    unfold UGraph.Loop
    generalize H.ends f = r at *
    induction r using Sym2.inductionOn with
    | _ i j => exact congrArg Prod.snd (show (x,i) = (x,j) from h)
  rintro (⟨e,i,j⟩|⟨x,f⟩) (⟨a,b,c⟩|⟨y,g⟩) h
  · have r := congrArg (Sym2.map Prod.fst) h
    rw [projection,projection] at r
    obtain rfl := s.2 r
    rcases Sym2.eq_iff.mp h with ⟨l,r⟩|⟨l,r⟩
    · rw [show i = b from congrArg Prod.snd l,show j = c from congrArg Prod.snd r]
    apply (s.1 e _).elim
    exact (congrArg Sym2.IsDiag (G.ends e).out_eq).mp (congrArg Prod.fst l)
  · exact (disjoint s.1 H e i j y g h).elim
  · exact (disjoint s.1 H a b c x f h.symm).elim
  change (H.ends f).map (Prod.mk x) = (H.ends g).map (Prod.mk y) at h
  have r := congrArg (Sym2.map Prod.snd) h
  have eq : f = g := t.2 (by simpa [Sym2.map_map,Function.comp_def] using r)
  subst g
  generalize H.ends f = r at h
  induction r using Sym2.inductionOn with
  | _ i j =>
    simp only [Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at h
    grind

theorem complete (s : G.Complete) (t : H.Complete) : (graph G H).Complete := by
  refine ⟨simple s.1 t.1,fun x y h => (adj G H x y).mpr ?_⟩
  by_cases e : x.1 = y.1
  · exact .inl ⟨e,t.2 _ _ fun c => h (Prod.ext e c)⟩
  exact .inr (s.2 _ _ e)

theorem size [Fintype E] [Fintype F] [Fintype V] [Fintype W] (G : UGraph V E) (H : UGraph W F) :
    (graph G H).size = G.size * H.order ^ 2 + G.order * H.size := by
  simp [UGraph.size,UGraph.order,sq]

theorem excess [Fintype E] [Fintype F] [Fintype V] [Fintype W]
    (P : Replacement.Ports G W) (H : UGraph W F) :
    (graph G H).size + G.size = (Replacement.graph P H).size + G.size * H.order ^ 2 := by
  rw [size,Replacement.size]
  omega

end LexProduct

end
end Xu
