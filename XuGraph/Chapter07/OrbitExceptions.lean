import XuGraph.Chapter07.BipartiteAction
import XuGraph.Chapter01.Cartesian

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

def triangleIsolate : UGraph (Option (Fin 3)) (Fin 3) :=
  ⟨inferInstance,fun i => s(some i,some (i+1))⟩

theorem triangle_isolate : triangleIsolate.Simple ∧ triangleIsolate.EdgeTransitive ∧
    triangleIsolate.Bare none ∧ ¬(∃ k, triangleIsolate.Regular k) ∧
    ¬triangleIsolate.Bipartite := by
  refine ⟨?_,fun i j => ?_,?_,?_,?_⟩
  · unfold Simple Loop Function.Injective
    decide +kernel
  · let f := Equiv.addLeft (j-i)
    let p := Equiv.optionCongr f
    have r (a : Fin 3) : (triangleIsolate.ends a).map p = triangleIsolate.ends (f a) := by
      change s(some (j-i+a),some (j-i+(a+1))) = s(some (j-i+a),some (j-i+a+1))
      rw [add_assoc]
    have e : f i = j := sub_add_cancel _ _
    refine ⟨⟨p,Induced.point (G := triangleIsolate) (H := triangleIsolate)
      (q := f) (fun a => (r a).symm)⟩,(r i).trans (congrArg triangleIsolate.ends e)⟩
  · unfold Bare Inc
    decide +kernel
  · rintro ⟨k,h⟩
    exact (by decide +kernel : triangleIsolate.degree none ≠ triangleIsolate.degree (some 0))
      ((h none).trans (h _).symm)
  rintro ⟨f,_,h⟩
  have a := h (some 0) (some 1) ⟨0,rfl⟩
  have b := h (some 1) (some 2) ⟨1,rfl⟩
  have c := h (some 2) (some 0) ⟨2,rfl⟩
  cases e : f (some 0) <;> cases r : f (some 1) <;> cases s : f (some 2) <;> simp_all

theorem empty_odd : (emptyGraph (Fin 3)).Simple ∧ (emptyGraph (Fin 3)).Regular 0 ∧
    Odd (emptyGraph (Fin 3)).order ∧ (emptyGraph (Fin 3)).SymmetricGraph ∧
    (emptyGraph (Fin 3)).Bipartite := by
  have s : (emptyGraph (Fin 3)).Simple := ⟨fun e => (nomatch e),fun e => (nomatch e)⟩
  have r : (emptyGraph (Fin 3)).Regular 0 := by unfold Regular;decide +kernel
  exact ⟨s,r,⟨1,rfl⟩,⟨regular_zero_transitive s r,fun e => nomatch e⟩,
    (emptyGraph _).bipartite_of_coloring (fun _ => false)
      (by rintro x y ⟨e,_⟩;exact nomatch e)⟩

theorem complete_pair_edge (V W : Type*) [Nonempty V] [Nonempty W] :
    (completeBipartite V W).EdgeTransitive := by
  rintro ⟨x,y⟩ ⟨u,v⟩
  let p := Equiv.swap x u
  let q := Equiv.swap y v
  have h : (completeBipartite V W).Induced (completeBipartite V W)
      (Equiv.sumCongr p q) (Equiv.prodCongr p q) := fun _ => rfl
  refine ⟨⟨_,h.point⟩,?_⟩
  change s(Sum.inl (p x),Sum.inr (q y)) = s(Sum.inl u,Sum.inr v)
  simp [p,q]

theorem biclique_symmetric (V : Type*) [Nonempty V] : (biclique V).SymmetricGraph := by
  have h (p q : Equiv.Perm V) : (biclique V).Induced (biclique V)
      (Equiv.sumCongr p q) (Equiv.prodCongr p q) := fun _ => rfl
  have f : (biclique V).Induced (biclique V)
      (Equiv.sumComm V V) (Equiv.prodComm V V) := fun _ => Sym2.eq_swap
  have l (x y : V) : PointSimilar (biclique V).Adj (.inl x) (.inl y) :=
    ⟨⟨_,(h (Equiv.swap x y) 1).point⟩,congrArg Sum.inl (Equiv.swap_apply_left x y)⟩
  have m (x : V) : PointSimilar (biclique V).Adj (.inl x) (.inr x) := ⟨⟨_,f.point⟩,rfl⟩
  refine ⟨?_,complete_pair_edge _ _⟩
  rintro (x|x) (y|y)
  · exact l x y
  · exact (l x y).trans (m y)
  · exact (m x).symm.trans (l x y)
  exact (m x).symm.trans ((l x y).trans (m y))

theorem figure711_right :
    (completeBipartite Unit Bool).EdgeTransitive ∧ ¬(completeBipartite Unit Bool).VertexTransitive := by
  let T := completeBipartite Unit Bool
  have s : T.Simple := by unfold Simple Loop Function.Injective;decide +kernel
  refine ⟨complete_pair_edge _ _,fun a => ?_⟩
  exact (by decide +kernel : T.degree (.inl ()) ≠ T.degree (.inr true))
    (similar_degrees s (a _ _))

end UGraph

end
end Xu
