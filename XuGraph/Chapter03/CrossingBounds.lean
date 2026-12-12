import XuGraph.Chapter03.CrossingDrawing
import XuGraph.Chapter03.PlaneDegrees
import XuGraph.Chapter01.Diameter

namespace Xu.UGraph
open Finset unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] {G : UGraph V E}

theorem crossing_removal (G : UGraph V E) (B : Finset E) :
    ∃ A ⊆ B, (G.onEdges A).Planar ∧ B.card ≤ A.card + G.crossingNumber := by
  obtain ⟨T,C,m,c⟩ := G.crossing_minimum
  let D := C.image fun q => q.1.out.1
  let A := B \ D
  refine ⟨A,sdiff_subset,?_,?_⟩
  · apply T.uncrossed (Function.Embedding.subtype (fun e => e ∈ A))
    intro e f n z a
    have b := m e.val f.val (fun eq => n (Subtype.ext eq)) z a
    let u := s(e.val,f.val)
    have k : u.out.1 ∈ D := mem_image.mpr ⟨_,b,rfl⟩
    have h : u.out.1 ∈ u := by
      have w : u.out.1 ∈ s(u.out.1,u.out.2) := Sym2.mem_iff.mpr (.inl rfl)
      rwa [show s(u.out.1,u.out.2) = u from u.out_eq] at w
    rcases Sym2.mem_iff.mp h with i|i
    · exact (mem_sdiff.mp e.property).2 (i ▸ k)
    exact (mem_sdiff.mp f.property).2 (i ▸ k)
  have l : D.card ≤ G.crossingNumber := card_image_le.trans c
  have h : B ⊆ A ∪ D := by
    intro x hx
    by_cases a : x ∈ D
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,a⟩)
  exact ((card_le_card h).trans (card_union_le A D)).trans (Nat.add_le_add_left l _)

theorem crossing_bound (s : G.Simple) (n : 3 ≤ G.order) :
    G.size + 6 ≤ 3*G.order + G.crossingNumber := by
  obtain ⟨A,_,p,r⟩ := G.crossing_removal univ
  have h := p.edges (simple_on s A) n
  rw [size,Fintype.card_coe] at h
  change A.card + 6 ≤ 3*G.order at h
  rw [card_univ] at r
  unfold size
  omega

theorem crossing_parts (s : G.Simple) (n : 3 ≤ G.order) (B : Finset E) (q : V → Bool)
    (surj : Function.Surjective q)
    (b : ∀ e ∈ B, ∃ x y, G.ends e = s(x,y) ∧ q x ≠ q y) :
    B.card + 4 ≤ 2*G.order + G.crossingNumber := by
  obtain ⟨A,a,p,r⟩ := G.crossing_removal B
  have k : (G.onEdges A).Bipartite := by
    refine ⟨q,surj,?_⟩
    rintro u v ⟨e,t⟩
    obtain ⟨x,y,h,d⟩ := b e (a e.property)
    rcases Sym2.eq_iff.mp (h.symm.trans t) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d
    exact d.symm
  have h := p.bipartite_edges (simple_on s A) k n
  rw [size,Fintype.card_coe] at h
  change A.card + 4 ≤ 2*G.order at h
  omega

theorem crossing_five [DecidableEq V] (s : G.Simple) (r : G.crossingNumber ≤ 5) :
    G.minDegree ≤ 5 := by
  by_cases n : 3 ≤ G.order
  · by_contra! k
    have a := crossing_bound s n
    have b := (Nat.mul_le_mul_left G.order (show 6 ≤ G.minDegree from k)).trans G.average_bounds.1
    omega
  obtain ⟨x⟩ := G.vertices
  have l : G.minDegree ≤ G.degree x := inf'_le _ (mem_univ x)
  rw [G.simple_degree s] at l
  have a := (G.toSimpleGraph s).degree_lt_card_verts x
  unfold order at n
  omega

def parallelPlane : sixParallel.Representation Plane where
  point := ⟨fun b => (if b then 1 else 0,0),by
    intro a b h
    cases a <;> cases b <;> simp_all⟩
  first _ := false
  last _ := true
  endpoints _ := rfl
  curve e := {
    toFun := fun t => ((t : ℝ),Space.height t * Space.index e)
    continuous_toFun := continuous_subtype_val.prodMk (Space.height_cont.mul continuous_const)
    source' := by simp [Space.height]
    target' := by simp [Space.height]
  }
  avoids := by
    intro e t h b eq
    have v : (t : ℝ) = if b then 1 else 0 := congrArg Prod.fst eq
    cases b
    · exact h.1.ne' (Subtype.ext v)
    exact h.2.ne (Subtype.ext v)
  unique := by
    intro e t h a u eq
    obtain rfl : t = u := Subtype.ext (congrArg Prod.fst eq)
    exact ⟨Space.index.injective (mul_left_cancel₀ (Space.high h).ne' (congrArg Prod.snd eq)),rfl⟩

theorem parallel_crossing : sixParallel.crossingNumber = 0 ∧ sixParallel.minDegree = 6 :=
  let f := Complex.equivRealProdCLM.symm
  ⟨(crossing_zero _).mpr ⟨parallelPlane.map f f.continuous.continuousOn f.injective.injOn⟩,
    sixParallel_counterexample.2.2.1⟩

end
end Xu.UGraph
