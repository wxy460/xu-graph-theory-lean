import XuGraph.Chapter03.SmallDegrees
import XuGraph.Chapter03.Layers
import XuGraph.Chapter01.Isomorphisms
import XuGraph.Chapter03.StraightReduction

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section

theorem pair_coordinates {V : Type*} [Fintype V] (f : V → V) (invol : Function.Involutive f)
    (ne : ∀ x, x ≠ f x) (n : Fintype.card V = 6) :
    ∃ g : V ≃ Fin 3 × Bool, ∀ x, g (f x) = ((g x).1,!(g x).2) := by
  let i := Fintype.equivFin V
  let T := {x : V // i x < i (f x)}
  let e (p : T × Bool) := if p.2 then f p.1 else p.1.val
  have k (x y : T) : x.val ≠ f y.val := by
    intro q
    have h := x.property
    rw [q,invol] at h
    exact y.property.not_gt h
  have b : Function.Bijective e := by
    constructor
    · rintro ⟨x,_|_⟩ ⟨y,_|_⟩ h <;> simp only [e,Bool.false_eq_true,↓reduceIte] at h
      · rw [Subtype.ext h]
      · exact (k x y h).elim
      · exact (k y x h.symm).elim
      rw [show x = y from Subtype.ext (invol.injective h)]
    intro x
    rcases lt_or_gt_of_ne (i.injective.ne (ne x)) with a|a
    · exact ⟨(⟨x,a⟩,false),rfl⟩
    exact ⟨(⟨f x,by rw [invol];exact a⟩,true),invol x⟩
  let a := Equiv.ofBijective e b
  have t := Fintype.card_congr a
  rw [Fintype.card_prod,Fintype.card_bool] at t
  let j := Fintype.equivFinOfCardEq (show Fintype.card T = 3 by omega)
  let g := a.symm.trans (Equiv.prodCongr j (Equiv.refl Bool))
  have r (x : T) (y : Bool) : g (e (x,y)) = (j x,y) := by
    change g (a (x,y)) = _
    simp [g]
  refine ⟨g,fun x => ?_⟩
  obtain ⟨⟨v,_|_⟩,rfl⟩ := b.2 x
  · rw [r,show f (e (v,false)) = e (v,true) from rfl,r];rfl
  rw [r,show f (e (v,true)) = e (v,false) from invol v.val,r];rfl

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : UGraph V E}

theorem regular_four_model (s : G.Simple) (r : G.Regular 4) (n : G.order = 6) :
    ∃ g : V ≃ Fin 3 × Bool, ∀ x y, G.Adj x y ↔ (g x).1 ≠ (g y).1 := by
  let L := (G.toSimpleGraph s)ᶜ
  have one (x : V) : (L.neighborFinset x).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    unfold L
    rw [SimpleGraph.degree_compl,← G.simple_degree s,r]
    unfold order at n
    omega
  choose f k using fun x => card_eq_one.mp (one x)
  have u (x y : V) : x ≠ y ∧ ¬G.Adj x y ↔ y = f x := by
    have h := L.mem_neighborFinset x y
    rw [k,mem_singleton] at h
    exact ((G.toSimpleGraph s).compl_adj x y).symm.trans h.symm
  have a (x) := (u x (f x)).mpr rfl
  have inv : Function.Involutive f :=
    fun x => ((u (f x) x).mp ⟨(a x).1.symm,fun h => (a x).2 (G.adj_symm h)⟩).symm
  obtain ⟨g,t⟩ := pair_coordinates f inv (fun x => (a x).1) n
  refine ⟨g,fun x y => ?_⟩
  constructor
  · intro h b
    have ne := g.injective.ne (distinct_adj s h)
    have l : (g y).2 = !(g x).2 := by
      have j : (g x).2 ≠ (g y).2 := fun eq => ne (Prod.ext b eq)
      cases u : (g x).2 <;> cases v : (g y).2 <;> simp_all only [ne_eq,Bool.not_true,Bool.not_false,not_true_eq_false]
    exact ((u x y).mpr (g.injective (by rw [t];exact Prod.ext b.symm l))).2 h
  intro h
  by_contra v
  have w := (u x y).mp ⟨fun eq => h (eq ▸ rfl),v⟩
  rw [w,t] at h
  exact h rfl

end
end Xu.UGraph

namespace Xu.Grid
open UGraph

theorem octahedron_regular : (graph octahedronE).Regular 4 := by
  unfold Regular degree
  decide +kernel

theorem octahedron_maximal : (graph octahedronE).MaximalPlanar :=
  maximal_of_size octahedronPlanar.1 octahedronPlanar.2.planar (by decide) (by decide)

theorem unique_octahedron {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {G : UGraph V E} (m : G.MaximalPlanar) (r : G.Regular 4) : G.Isomorphic (graph octahedronE) := by
  classical
  have a := G.regular_count r
  obtain ⟨v⟩ := G.vertices
  have h := r v
  rw [G.simple_degree m.1] at h
  have n : 4 < G.order := h ▸ (G.toSimpleGraph m.1).degree_lt_card_verts v
  have b := m.edges (by omega)
  obtain ⟨p,j⟩ := regular_four_model m.1 r (by omega)
  obtain ⟨q,k⟩ := regular_four_model octahedronPlanar.1 octahedron_regular (by decide)
  refine (iso_iff m.1.2 octahedronPlanar.1.2).mpr ⟨p.trans q.symm,fun x y => ?_⟩
  simp only [j,k,Equiv.trans_apply,Equiv.apply_symm_apply]

end Xu.Grid
