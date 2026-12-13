import XuGraph.Chapter07.OrbitDegrees
import XuGraph.Chapter07.EdgeAction
import XuGraph.Chapter07.ArcAction
import XuGraph.Chapter07.PetersenTable
import XuGraph.Chapter01.GirthFive

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

def EdgeSimilar (G : UGraph V E) (a b : E) :=
  ∃ p : G.pointGroup, (G.ends a).map p.val = G.ends b

def EdgeTransitive (G : UGraph V E) := ∀ a b, G.EdgeSimilar a b

theorem EdgeSimilar.via (s : G.Simple) (a b : E) :
    G.EdgeSimilar a b ↔ ∃ p : G.pointGroup, edgeAction s p a = b := by
  refine exists_congr fun p => ?_
  rw [← (edgeAction_ends s p a),s.2.eq_iff]

theorem EdgeSimilar.equivalence (s : G.Simple) : Equivalence G.EdgeSimilar := by
  constructor
  · intro i;exact (via s _ _).mpr ⟨1, by rw [map_one];rfl⟩
  · intro i j h
    obtain ⟨p,rfl⟩ := (via s _ _).mp h
    exact (via s _ _).mpr ⟨p⁻¹,by rw [map_inv];exact (edgeAction s p).symm_apply_apply _⟩
  intro i j l a b
  obtain ⟨p,rfl⟩ := (via s _ _).mp a
  obtain ⟨q,rfl⟩ := (via s _ _).mp b
  exact (via s _ _).mpr ⟨q*p,by rw [map_mul];rfl⟩

theorem line_transitive (s : G.Simple) (t : G.EdgeTransitive) :
    PointTransitive G.line.Adj := by
  intro i j
  obtain ⟨p,h⟩ := (EdgeSimilar.via s i j).mp (t i j)
  exact ⟨⟨edgeAction s p,edgeAction_edge s p⟩,h⟩

theorem complete_edge_transitive (h : G.Complete) : G.EdgeTransitive := by
  intro a b
  obtain ⟨⟨u,v⟩,f⟩ := Sym2.mk_surjective (G.ends a)
  obtain ⟨⟨i,j⟩,g⟩ := Sym2.mk_surjective (G.ends b)
  have i₁ : u ≠ v := fun t => h.1.1 a (by rw [Loop,← f];exact t)
  have i₂ : i ≠ j := fun t => h.1.1 b (by rw [Loop,← g];exact t)
  obtain ⟨p,k,l⟩ := pair_perm i₁ i₂
  refine ⟨(completeGroupIso h).symm p,?_⟩
  change (G.ends a).map p = G.ends b
  rw [← f,← g]
  change s(p u,p v) = s(i,j)
  rw [k,l]

end UGraph

namespace Petersen

theorem transitive : petersen.VertexTransitive :=
  (transitive_congr group_pairs).mpr
    (UGraph.line_transitive pairs_complete.1 (UGraph.complete_edge_transitive pairs_complete))

theorem euler_counter : petersen.Connected ∧ petersen.VertexTransitive ∧ ¬petersen.Eulerian := by
  refine ⟨petersen.diameter_finite.mp ?_, transitive,fun a => ?_⟩
  · rw [UGraph.petersen_girth.2.2.2]
    norm_num
  have h := (petersen.euler_iff.mp a).2 (false,0)
  rw [UGraph.petersen_girth.2.1] at h
  exact (by decide : ¬Even 3) h

end Petersen

namespace DGraph
variable {D : DGraph V E}

def EdgeSimilar (D : DGraph V E) (a b : E) :=
  ∃ p : D.pointGroup, p.val (D.tail a) = D.tail b ∧ p.val (D.head a) = D.head b

def EdgeTransitive (D : DGraph V E) := ∀ a b, D.EdgeSimilar a b

theorem EdgeSimilar.equivalence (D : DGraph V E) : Equivalence D.EdgeSimilar := by
  constructor
  · exact fun _ => ⟨1,rfl,rfl⟩
  · rintro _ _ ⟨p,h,g⟩
    refine ⟨p⁻¹,?_,?_⟩
    · rw [← h];exact p.val.symm_apply_apply _
    rw [← g];exact p.val.symm_apply_apply _
  rintro _ _ _ ⟨p,h,g⟩ ⟨q,i,j⟩
  exact ⟨q*p,(congrArg q.val h).trans i,(congrArg q.val g).trans j⟩

theorem EdgeSimilar.via (s : D.Simple) (a b : E) :
    D.EdgeSimilar a b ↔ ∃ p : D.pointGroup, edgeAction s p a = b := by
  refine exists_congr fun p => ?_
  rw [← s.2.eq_iff,edgeAction_ends s p a]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

end DGraph

end
end Xu
