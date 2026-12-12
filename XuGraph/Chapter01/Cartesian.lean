import XuGraph.Chapter01.LineDistance
import XuGraph.Chapter01.Degrees

namespace Xu
variable {V W U E F A : Type*}
open Finset

abbrev ProductEdges (V W E F : Type*) := (E × W) ⊕ (V × F)

namespace DGraph
variable (D : DGraph V E) (H : DGraph W F)

def cartesian : DGraph (V × W) (ProductEdges V W E F) where
  vertices := by obtain ⟨x⟩ := D.vertices; obtain ⟨y⟩ := H.vertices; exact ⟨(x,y)⟩
  ends
    | .inl (e,b) => ((D.tail e,b),(D.head e,b))
    | .inr (a,f) => ((a,H.tail f),(a,H.head f))

theorem cartesian_arc (x y : V × W) :
    (D.cartesian H).Arc x y ↔
    (D.Arc x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Arc x.2 y.2) := by
  obtain ⟨x,b⟩ := x
  obtain ⟨y,c⟩ := y
  constructor
  · rintro ⟨(⟨e,z⟩ | ⟨u,f⟩),h⟩
    · change ((D.tail e,z),(D.head e,z)) = ((x,b),(y,c)) at h
      cases h
      exact .inl ⟨⟨e,rfl⟩,rfl⟩
    · change ((u,H.tail f),(u,H.head f)) = ((x,b),(y,c)) at h
      cases h
      exact .inr ⟨rfl,f,rfl⟩
  · simp only
    rintro (⟨⟨e,h⟩,rfl⟩ | ⟨rfl,f,h⟩)
    · exact ⟨.inl (e,b),by simp [cartesian,tail,head,h]⟩
    exact ⟨.inr (x,f),by simp [cartesian,tail,head,h]⟩

theorem cartesian_counts [Fintype V] [Fintype W] [Fintype E] [Fintype F] :
    (D.cartesian H).order = D.order * H.order ∧
    (D.cartesian H).size = D.order * H.size + H.order * D.size := by
  simp [order,size,ProductEdges,add_comm,mul_comm]

theorem cartesian_degrees [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] (x : V) (y : W) :
    (D.cartesian H).outDegree (x,y) = D.outDegree x + H.outDegree y ∧
    (D.cartesian H).inDegree (x,y) = D.inDegree x + H.inDegree y := by
  simp [outDegree,inDegree,ProductEdges,Fintype.sum_sum_type,Fintype.sum_prod_type,
    cartesian,tail,head,ite_and,sum_ite_irrel]
  simp only [card_filter]
  exact ⟨rfl,rfl⟩

end DGraph

namespace UGraph
variable (G : UGraph V E) (H : UGraph W F)

def cartesian : UGraph (V × W) (ProductEdges V W E F) where
  vertices := by obtain ⟨x⟩ := G.vertices; obtain ⟨y⟩ := H.vertices; exact ⟨(x,y)⟩
  ends
    | .inl (e,b) => (G.ends e).map (fun a => (a,b))
    | .inr (a,f) => (H.ends f).map (fun b => (a,b))

theorem cartesian_adj (x y : V × W) :
    (G.cartesian H).Adj x y ↔
    (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2) := by
  obtain ⟨x,b⟩ := x
  obtain ⟨y,c⟩ := y
  simp only
  constructor
  · rintro ⟨(⟨e,z⟩ | ⟨u,f⟩),h⟩
    · change (G.ends e).map (fun a => (a,z)) = s((x,b),(y,c)) at h
      generalize q : G.ends e = w at h
      induction w using Sym2.inductionOn with
      | _ i j =>
        simp only [Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
        · exact .inl ⟨⟨e,q⟩,rfl⟩
        exact .inl ⟨⟨e,q.trans (Sym2.eq_swap ..)⟩,rfl⟩
    · change (H.ends f).map (fun b => (u,b)) = s((x,b),(y,c)) at h
      generalize q : H.ends f = w at h
      induction w using Sym2.inductionOn with
      | _ i j =>
        simp only [Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
        · exact .inr ⟨rfl,f,q⟩
        exact .inr ⟨rfl,f,q.trans (Sym2.eq_swap ..)⟩
  · rintro (⟨⟨e,h⟩,rfl⟩ | ⟨rfl,f,h⟩)
    · exact ⟨.inl (e,b),by simp [cartesian,h]⟩
    exact ⟨.inr (x,f),by simp [cartesian,h]⟩

theorem cartesian_counts [Fintype V] [Fintype W] [Fintype E] [Fintype F] :
    (G.cartesian H).order = G.order * H.order ∧
    (G.cartesian H).size = G.order * H.size + H.order * G.size := by
  simp [order,size,ProductEdges,add_comm,mul_comm]

theorem cartesian_degree [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] (x : V) (y : W) :
    (G.cartesian H).degree (x,y) = G.degree x + H.degree y := by
  rw [degree,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm (s := (univ : Finset V))]
  congr 1
  · apply sum_congr rfl
    intro e _
    change (∑ b : W, multiplicity (x,y) ((G.ends e).map (fun a => (a,b)))) = _
    generalize G.ends e = z
    induction z using Sym2.inductionOn with
    | _ i j =>
      simp [multiplicity,sum_add_distrib,ite_and,sum_ite_irrel]
  · apply sum_congr rfl
    intro f _
    change (∑ a : V, multiplicity (x,y) ((H.ends f).map (fun b => (a,b)))) = _
    generalize H.ends f = z
    induction z using Sym2.inductionOn with
    | _ i j =>
      simp [multiplicity,sum_add_distrib,ite_and]

end UGraph
end Xu
