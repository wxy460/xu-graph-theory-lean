import XuGraph.Chapter07.GrayLiftDeck
import XuGraph.Chapter07.GrayLiftTransport
import XuGraph.Chapter07.GrayLiftDescent

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


theorem inherits [Finite V] [Fact p.Prime] (h : Linked F) (big : 3 < p)
    (pc : ¬p ∣ Nat.card V) (o : V) : Linked (joins F o p) := by
  have m := moves h.symm h.move o p
  refine ⟨⟨symm h.symm _ _,degree h.size,m,?_⟩,connected h.symm⟩
  intro x y e w
  apply (projection h.symm h.reach o p).obstruction big pc (degree h.size) (connected h.symm)
    (free h.symm) (isP h.symm _ _) h.toCubicPair e
  have t (u : Vertex F o p) : PointSimilar (joins F o p) x u := by
    have b : Nonempty {v // joins F o p u v} := (Nat.card_pos_iff.mp (by
      rw [degree h.size];decide)).1
    obtain ⟨⟨v,i⟩⟩ := b
    obtain ⟨g,l|l⟩ := m e i
    · exact ⟨g,l.1⟩
    exact w.trans ⟨g,l.2⟩
  exact fun u v => (t u).symm.trans (t v)

theorem edged (h : EdgeMotion G.Adj) : G.EdgeTransitive := by
  intro e f
  obtain ⟨⟨i,j⟩,l⟩ := Sym2.mk_surjective (G.ends e)
  obtain ⟨⟨u,v⟩,r⟩ := Sym2.mk_surjective (G.ends f)
  obtain ⟨p,m⟩ := h (show G.Adj i j from ⟨e,l.symm⟩) (show G.Adj u v from ⟨f,r.symm⟩)
  refine ⟨p,?_⟩
  rw [← l,← r]
  change s(p.val i,p.val j) = s(u,v)
  exact Sym2.eq_iff.mpr m

def simple (h : Linked F) : SimpleGraph V where
  Adj := F
  symm := h.symm
  loopless := ⟨fun _ e => h.apart e (PointSimilar.refl _)⟩

def diagramOf [Nonempty V] (h : Linked F) := UGraph.asGraph (simple h)

theorem realizes [Nonempty V] [Fintype V] [DecidableEq V] (h : Linked F) :
    let G := diagramOf h
    G.Simple ∧ G.Connected ∧ G.Regular 3 ∧ G.Semisymmetric := by
  let H := diagramOf h
  have s : H.Simple := UGraph.asGraph_simple _
  have e : H.Adj = F := funext fun _ => funext fun _ => propext (UGraph.asGraph_adj _ _ _)
  have r : H.Regular 3 := by
    intro x
    rw [UGraph.degree_eq_row s,e]
    have c := h.size x
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at c
    exact c
  refine ⟨s,?_,r,⟨3,r⟩,edged (by change EdgeMotion H.Adj;rw [e];exact h.move),?_⟩
  · change ∀ x y, ReflTransGen H.Adj x y
    rw [e];exact h.reach
  change ¬PointTransitive H.Adj
  rw [e]
  obtain ⟨x⟩ := ‹Nonempty V›
  have b : Nonempty {v // F x v} := (Nat.card_pos_iff.mp (by rw [h.size];decide)).1
  obtain ⟨⟨y,i⟩⟩ := b
  exact fun a => h.apart i (a x y)

end Lift

end Flags.Cubic

end
end Xu
