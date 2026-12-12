import XuGraph.Chapter03.ThinDual
import XuGraph.Chapter03.Minors

namespace Xu.UGraph
open Finset
variable {V W E F Y : Type*} {G : UGraph V E} {H : UGraph W F} {K : UGraph Y E}

theorem Preserves.even_map [DecidableEq V] [DecidableEq W] {φ : W ↪ V} {j : F ↪ E}
    (h : H.Preserves G φ j) (S : Finset F) : H.EvenOn S ↔ G.EvenOn (S.map j) := by
  have eq (x : W) : G.degreeOn (S.map j) (φ x) = H.degreeOn S x := by
    rw [degreeOn,degreeOn,sum_map]
    apply sum_congr rfl
    intro e _
    rw [← h,← H.at_pair,Sym2.map_mk]
    simp [multiplicity]
  constructor
  · intro a y
    by_cases t : y ∈ Set.range φ
    · obtain ⟨x,rfl⟩ := t
      rw [eq]
      exact a x
    have z : G.degreeOn (S.map j) y = 0 := by
      rw [degreeOn,sum_map]
      apply sum_eq_zero
      intro e _
      have n (x) : φ x ≠ y := fun d => t ⟨x,d⟩
      rw [← h,← H.at_pair,Sym2.map_mk]
      simp [multiplicity,n]
    rw [z]
    exact ⟨0,rfl⟩
  intro a x
  rw [← eq]
  exact a _

def dropped (G : UGraph V E) (j : F ↪ E) : UGraph V {e // e ∉ Set.range j} :=
  ⟨G.vertices,fun e => G.ends e.val⟩

theorem cut_collapse (f : V → W) (j : F ↪ E)
    (ends : ∀ e, H.ends e = (G.ends (j e)).map f)
    (merge : ∀ e ∉ Set.range j, ∀ x y, G.ends e = s(x,y) → f x = f y)
    (fiber : ∀ x y, f x = f y → (G.dropped j).related.r x y)
    (S : Finset F) : H.CutEdges S ↔ G.CutEdges (S.map j) := by
  have k (U : Set W) (i : F) : i ∈ H.cut U ↔ j i ∈ G.cut (f ⁻¹' U) := by
    have p := ends i
    rw [← G.at_pair,Sym2.map_mk] at p
    rw [H.sides p,G.sides (G.at_pair _).symm]
    rfl
  constructor
  · rintro ⟨U,c⟩
    refine ⟨f ⁻¹' U,fun e => ?_⟩
    by_cases n : e ∈ Set.range j
    · obtain ⟨i,rfl⟩ := n
      rw [mem_map',c,k]
    have eq := merge _ n _ _ (G.at_pair e).symm
    rw [G.sides (G.at_pair _).symm,Set.mem_preimage,Set.mem_preimage,eq]
    exact iff_of_false (fun a => n (let ⟨i,_,d⟩ := mem_map.mp a; ⟨i,d⟩)) (fun b => b Iff.rfl)
  rintro ⟨U,c⟩
  have d : f ⁻¹' (f '' U) = U := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨x,m,a⟩
    have path : Relation.ReflTransGen (G.dropped j).Adj x y := fiber _ _ a
    clear a
    induction path with
    | refl => exact m
    | tail _ b ih =>
      obtain ⟨e,p⟩ := b
      have miss : e.val ∉ G.cut U := by
        intro y
        obtain ⟨i,_,t⟩ := mem_map.mp ((c _).mpr y)
        exact e.property ⟨i,t⟩
      exact (not_not.mp (mt (G.sides (S := U) (e := e.val) p).mpr miss)).mp ih
  refine ⟨f '' U,fun i => ?_⟩
  rw [k,d,← c,mem_map']

def shrinkAway (G : UGraph V E) (j : F ↪ E) :
    UGraph (Quotient (G.dropped j).related) F :=
  ⟨G.vertices.map (Quotient.mk _),fun i => (G.ends (j i)).map (Quotient.mk _)⟩

theorem shrinkAway_cut (G : UGraph V E) (j : F ↪ E) (S : Finset F) :
    (G.shrinkAway j).CutEdges S ↔ G.CutEdges (S.map j) := by
  refine cut_collapse (Quotient.mk _) j (fun _ => rfl) ?_ (fun _ _ => Quotient.exact) S
  intro e n x y p
  apply Quotient.sound
  exact Relation.ReflTransGen.single (show (G.dropped j).Adj x y from ⟨⟨e,n⟩,p⟩)

theorem contractEdge_cut {x y : V} {e : E} (n : x ≠ y) (p : G.ends e = s(x,y))
    (S : Finset {d // d ≠ e}) : (G.contractEdge e n p).CutEdges S ↔
    G.CutEdges (S.map (Function.Embedding.subtype _)) := by
  let j : {d // d ≠ e} ↪ E := Function.Embedding.subtype _
  refine cut_collapse (identifyEnds n) j (fun _ => rfl) ?_ ?_ S
  · intro d miss a b k
    have i : d = e := by_contra fun l => miss ⟨⟨d,l⟩,rfl⟩
    subst d
    rcases Sym2.eq_iff.mp (p.symm.trans k) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [identify_self,identify_other n n]
  have w : (G.dropped j).Adj x y := ⟨⟨e,fun ⟨i,d⟩ => i.property d⟩,p⟩
  have h (a : V) : (G.dropped j).related.r a (identifyEnds n a).val := by
    by_cases m : a = y
    · subst a
      rw [identify_self]
      exact Relation.ReflTransGen.single ((G.dropped j).adj_symm w)
    rw [identify_other n m]
  intro a b d
  exact (G.dropped j).related.trans (h a) (by rw [d];exact (G.dropped j).related.symm (h b))

theorem Preserves.has_dual [Finite E] {φ : W ↪ V} {j : F ↪ E}
    (h : H.Preserves G φ j) (d : G.HasDual) : H.HasDual := by
  classical
  letI := Fintype.ofFinite E
  obtain ⟨_,K,w⟩ := d
  suffices t : H.DualOn (K.shrinkAway j) from t.has_dual
  exact dual_of_even fun S => (h.even_map S).trans
    ((w.even_cut _).trans (K.shrinkAway_cut j S).symm)

theorem HasDual.contract [Finite V] [Finite E] (d : G.HasDual)
    {x y : V} {e : E} (n : x ≠ y) (p : G.ends e = s(x,y)) :
    (G.contractEdge e n p).HasDual := by
  classical
  letI := Fintype.ofFinite E
  obtain ⟨_,K,w⟩ := d
  have b : (K.deletedEdge e).Preserves K (Function.Embedding.refl _)
      (Function.Embedding.subtype _) := by
    intro a
    change Sym2.map (Function.Embedding.refl _) (K.ends a.val) = K.ends a.val
    rw [← K.at_pair]
    rfl
  suffices t : (K.deletedEdge e).DualOn (G.contractEdge e n p) from t.symm.has_dual
  exact dual_of_even fun S => (b.even_map S).trans
    ((w.symm.even_cut _).trans (contractEdge_cut n p S).symm)

theorem MinorOf.has_dual (m : H.MinorOf G) : ∀ [Finite V] [Finite E], G.HasDual → H.HasDual := by
  induction m with
  | sub h => exact fun d => h.has_dual d
  | contract n p _ ih => exact fun d => ih (d.contract n p)

end Xu.UGraph
