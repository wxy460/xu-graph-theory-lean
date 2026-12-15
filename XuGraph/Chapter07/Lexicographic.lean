import XuGraph.Chapter07.ReplacementPorts
import XuGraph.Chapter07.BoxSubgraph

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace LexProduct

def graph (G : UGraph V E) (H : UGraph W F) : UGraph (V × W) ((E × W × W) ⊕ V × F) where
  vertices := ⟨G.vertices.some,H.vertices.some⟩
  ends
    | .inl (e,i,j) => s(((G.ends e).out.1,i),((G.ends e).out.2,j))
    | .inr (x,f) => (H.ends f).map (Prod.mk x)

theorem projection (G : UGraph V E) (H : UGraph W F) (e : E) (i j : W) :
    ((graph G H).ends (.inl (e,i,j))).map Prod.fst = G.ends e :=
  (G.ends e).out_eq

theorem across (G : UGraph V E) (H : UGraph W F) (p q : V × W) (e : E) :
    (∃ i j, (graph G H).ends (.inl (e,i,j)) = s(p,q)) ↔ G.ends e = s(p.1,q.1) := by
  constructor
  · rintro ⟨i,j,h⟩
    rw [← projection G H e i j,h,Sym2.map_mk]
  intro h
  have t : s((G.ends e).out.1,(G.ends e).out.2) = s(p.1,q.1) := (G.ends e).out_eq.trans h
  rcases Sym2.eq_iff.mp t with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨p.2,q.2,by simp only [graph,a,b]⟩
  exact ⟨q.2,p.2,by simp only [graph,a,b]; exact Sym2.eq_swap ..⟩

theorem inside (G : UGraph V E) (H : UGraph W F) (p q : V × W) (x : V) (f : F) :
    (graph G H).ends (.inr (x,f)) = s(p,q) ↔
      p.1 = x ∧ q.1 = x ∧ H.ends f = s(p.2,q.2) := by
  change (H.ends f).map (Prod.mk x) = _ ↔ _
  induction H.ends f using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    simp only [Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq]
    grind

theorem adj (G : UGraph V E) (H : UGraph W F) (p q : V × W) :
    (graph G H).Adj p q ↔ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ G.Adj p.1 q.1 := by
  constructor
  · rintro ⟨⟨e,i,j⟩|⟨x,f⟩,h⟩
    · exact .inr ⟨e,(across G H p q e).mp ⟨i,j,h⟩⟩
    obtain ⟨l,r,h⟩ := (inside G H p q x f).mp h
    exact .inl ⟨l.trans r.symm,f,h⟩
  rintro (⟨l,f,h⟩|⟨e,h⟩)
  · exact ⟨.inr (p.1,f),(inside G H p q p.1 f).mpr ⟨rfl,l.symm,h⟩⟩
  obtain ⟨i,j,b⟩ := (across G H p q e).mpr h
  exact ⟨.inl (e,i,j),b⟩

open Replacement (Ports)
variable (P : Ports G W) (H : UGraph W F)

def lift (_H : UGraph W F) : (E ⊕ V × F) ↪ ((E × W × W) ⊕ V × F) :=
  Function.Embedding.sumMap
    ⟨fun e => (e,(P.pos (e,false)).2,(P.pos (e,true)).2),fun _ _ b => congrArg Prod.fst b⟩
    (Function.Embedding.refl _)

theorem endpoints (a : E ⊕ V × F) :
    (graph G H).ends (lift P H a) = (Replacement.graph P H).ends a := by
  rcases a with e|⟨x,f⟩
  · change s(((G.ends e).out.1,(P.pos (e,false)).2),((G.ends e).out.2,(P.pos (e,true)).2)) =
      s(P.pos (e,false),P.pos (e,true))
    congr 1
    · exact Prod.ext (P.first (e,false)).symm rfl
    exact Prod.ext (P.first (e,true)).symm rfl
  rfl

theorem problem748a :
    ∃ L : Subgraph (graph G H).Inc, L.Spanning ∧ L.edges = Set.range (lift P H) ∧
      (Replacement.graph P H).Isomorphic ((graph G H).restrict L) := by
  obtain ⟨L,d,b,t⟩ := Boxes.image (G := Replacement.graph P H) (H := graph G H)
    (Function.Embedding.refl _) (lift P H) (by
      intro a
      rw [endpoints]
      exact (congrFun Sym2.map_id _).symm)
  exact ⟨L,by rw [Subgraph.Spanning,d]; exact Set.range_id,b,t⟩

end LexProduct

end
end Xu
