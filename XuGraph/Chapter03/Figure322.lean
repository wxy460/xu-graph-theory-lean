import XuGraph.Chapter03.Figure322Grid

namespace Xu.Figure322
open UGraph Pieces
noncomputable section
set_option maxHeartbeats 6500000

def zone : Fin 10 → Fin 5 := ![0,0,0,0,1,2,2,3,3,4]
def root : Fin 5 → Fin 10 := ![0,4,5,7,9]

theorem attachment : ∀ b e x, x ∈ H.ends e → ∃ i, original i = e ∧
    ∃ d, zone d = x ∧ pick b i ∈ (faces d).edges := by
  decide +kernel

variable {b : Bool} (k : (G.subdivide J).Preserves A vertex (pick b))

def plane := (grid.pull k).folded

theorem bridge : G.Bridge 7 := by
  obtain ⟨c,t⟩ := pullback
  apply (plane t).bridge_single.mpr
  refine ⟨{5},fun i => ?_⟩
  rw [G.sides (show G.ends i = s((edges i).1,(edges i).2) from rfl)]
  fin_cases i <;> decide

theorem geometry :
    ∃ f : Fin 5 ≃ (plane k).Face, f 0 = (plane k).exterior ∧
      ∀ e, (plane k).dual.ends e = (H.ends e).map f := by
  classical
  let R := plane k
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  obtain ⟨g,m⟩ := table
  have s : R.carrier ⊆ grid.carrier := grid.fold_in k
  let z (i : Fin 10) := (g i).parent s
  have j (u v : Fin 10) (e : Fin 15) (a : e ∈ (faces u).edges)
      (l : e ∈ (faces v).edges) (n : ∀ t i, pick t i ≠ e) : z u = z v :=
    grid.parent_merge (D := R) s (grid.fold_misses k (n b)) ((m u e).mpr a) ((m v e).mpr l)
  have d₀ : z 0 = z 1 := j 0 1 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d₁ : z 1 = z 2 := j 1 2 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d₂ : z 2 = z 3 := j 2 3 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d₃ : z 5 = z 6 := j 5 6 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d₄ : z 7 = z 8 := j 7 8 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have merge (i : Fin 10) : z (root (zone i)) = z i := by
    fin_cases i <;> first | rfl | exact d₀ | exact d₀.trans d₁ | exact d₀.trans (d₁.trans d₂) | exact d₃ | exact d₄
  have y : Function.Surjective (z ∘ root) := by
    intro U
    obtain ⟨W,rfl⟩ := grid.parent_onto (D := R) s U
    obtain ⟨i,rfl⟩ := g.surjective W
    exact ⟨zone i,merge i⟩
  have r := R.euler connected
  change 6 + R.faceCount = 9 + 2 at r
  let f := Equiv.ofBijective (z ∘ root) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨y,by rw [Fintype.card_fin,← Nat.card_eq_fintype_card];exact (by omega : 5 = R.faceCount)⟩)
  have boundary (e : Fin 9) (x : Fin 5) (h : x ∈ H.ends e) : R.dual.Inc e (f x) := by
    obtain ⟨i,rfl,d,rfl,l⟩ := attachment b e x h
    rw [R.dual_inc,show f (zone d) = z d from merge d]
    exact grid.fold_shows k i ((m _ _).mpr l)
  refine ⟨f,?_,?_⟩
  · have x : g 0 = grid.exterior := by
      obtain ⟨i,l⟩ := g.surjective grid.exterior
      have h : (0 : Fin 15) ∈ grid.boundary grid.exterior := Grid.hull_edge checked (by decide +kernel)
      have u : (7 : Fin 15) ∈ grid.boundary grid.exterior := Grid.hull_edge checked (by decide +kernel)
      rw [← l,m] at h u
      have a : ∀ v, 0 ∈ (faces v).edges → 7 ∈ (faces v).edges → v = 0 := by decide +kernel
      rwa [← a i h u]
    change (g 0).parent s = R.exterior
    rw [x]
    exact R.exterior_unique.unique (fun w => grid.exterior_spec
      (w.subset (grid.exterior.subset_parent s))) R.exterior_spec
  intro e
  change R.dual.ends e = Sym2.map f s((other e).1,(other e).2)
  rw [Sym2.map_mk]
  have a := boundary e _ (Sym2.mem_mk_left (other e).1 (other e).2)
  have c := boundary e _ (Sym2.mem_mk_right (other e).1 (other e).2)
  by_cases q : (other e).1 = (other e).2
  · have v : ∀ i, (other i).1 = (other i).2 → i = 7 := by decide +kernel
    have h := (R.dual_loop e).mpr (v e q ▸ bridge)
    obtain ⟨p,l⟩ := Inc.other_end a
    rw [Loop,l,Sym2.mk_isDiag_iff] at h
    rw [l,← h,← q]
  exact (Sym2.mem_and_mem_iff (f.injective.ne q)).mp ⟨a,c⟩

theorem duality : G.DualOn H := by
  obtain ⟨t,m⟩ := pullback
  obtain ⟨f,_,r⟩ := geometry m
  exact (show (plane m).Realizes H from ⟨f,r⟩).dualOn

theorem degrees : ∀ i, H.degree i = ![6,3,4,3,2] i := by decide +kernel

end
end Xu.Figure322
