import XuGraph.Chapter03.DMPFaces

namespace Xu.UGraph.Figure326
open Set unitInterval
noncomputable section

def ends : Fin 9 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(4,2)]
def pos : Fin 5 → Grid.Point := ![(0,6),(0,-6),(5,0),(2,1),(10,-1)]
abbrev G := Grid.graph ends
def H : Subgraph G.Inc where
  verts := univ
  edges := {i | i ≠ 8}
  nonempty := univ_nonempty
  closed := fun _ _ _ _ => trivial

theorem ok : Grid.test ends pos := by decide +kernel
def full := Grid.drawing ok
def good := full.restrict H
theorem extendible : good.Admissible := ⟨full,rfl⟩

def swapV : H.verts ↪ Fin 5 := (Function.Embedding.subtype _).trans
  (Equiv.swap (2 : Fin 5) 3).toEmbedding

def swapE : H.edges ↪ Fin 9 := (Function.Embedding.subtype _).trans
  ((Equiv.swap (1 : Fin 9) 3).trans (Equiv.swap 2 4)).toEmbedding

theorem compat : (G.restrict H).Preserves G swapV swapE := by
  intro e
  change ((G.restrict H).ends e).map ((Equiv.swap (2 : Fin 5) 3) ∘ Subtype.val) = _
  rw [← Sym2.map_map,G.restrict_ends]
  obtain ⟨i,h⟩ := e
  change i ≠ 8 at h
  change (G.ends i).map (Equiv.swap (2 : Fin 5) 3) =
    G.ends ((Equiv.swap (2 : Fin 9) 4) ((Equiv.swap 1 3) i))
  fin_cases i <;> first | contradiction | decide

def bad := full.pull compat
def B := G.hBranch H ⟨8,fun h => h rfl⟩
theorem unique_branch (C : Subgraph G.Inc) : G.IsBranch H C ↔ C = B := by
  constructor
  · rintro ⟨⟨i,h⟩,rfl⟩
    obtain rfl : i = 8 := by_contra h
    rfl
  rintro rfl
  exact ⟨_,rfl⟩

def gauge (z : ℂ) := min z.re (min (30 - 6*z.re - 5*z.im) (30 - 6*z.re + 5*z.im))

theorem gauge_zero (z : ℂ) (h : gauge z = 0) : z ∈ bad.carrier := by
  have r (a : ℝ) (w : ℂ) : (a • w).re = a * w.re := Complex.reCLM.map_smul a w
  have i (a : ℝ) (w : ℂ) : (a • w).im = a * w.im := Complex.imCLM.map_smul a w
  have l : 0 ≤ z.re ∧ 0 ≤ 30 - 6*z.re - 5*z.im ∧ 0 ≤ 30 - 6*z.re + 5*z.im := by
    simpa only [gauge,le_min_iff] using h.ge
  unfold gauge at h
  have j := h.le
  simp only [min_le_iff] at j
  rcases j with c|c|c
  · let t : I := ⟨(6-z.im)/12,by constructor <;> linarith⟩
    have a := bad.edge_mem ⟨0,show (0 : Fin 9) ≠ 8 by decide⟩ t
    apply Eq.mp (congrArg (· ∈ bad.carrier) ?_) a
    change Path.segment (Grid.point (0,6)) (Grid.point (0,-6)) t = z
    rw [Path.segment_apply,AffineMap.lineMap_apply_module]
    apply Complex.ext
    · rw [Complex.add_re];erw [r,r];norm_num [Grid.point,t];linarith
    · rw [Complex.add_im];erw [i,i];norm_num [Grid.point,t];linarith
  · let t : I := ⟨z.re/5,by constructor <;> linarith⟩
    have a := bad.edge_mem ⟨3,show (3 : Fin 9) ≠ 8 by decide⟩ t
    apply Eq.mp (congrArg (· ∈ bad.carrier) ?_) a
    change Path.segment (Grid.point (0,6)) (Grid.point (5,0)) t = z
    rw [Path.segment_apply,AffineMap.lineMap_apply_module]
    apply Complex.ext
    · rw [Complex.add_re];erw [r,r];norm_num [Grid.point,t]
    · rw [Complex.add_im];erw [i,i];norm_num [Grid.point,t];linarith
  · let t : I := ⟨z.re/5,by constructor <;> linarith⟩
    have a := bad.edge_mem ⟨4,show (4 : Fin 9) ≠ 8 by decide⟩ t
    apply Eq.mp (congrArg (· ∈ bad.carrier) ?_) a
    change Path.segment (Grid.point (0,-6)) (Grid.point (5,0)) t = z
    rw [Path.segment_apply,AffineMap.lineMap_apply_module]
    apply Complex.ext
    · rw [Complex.add_re];erw [r,r];norm_num [Grid.point,t]
    · rw [Complex.add_im];erw [i,i];norm_num [Grid.point,t];linarith

theorem no_place : bad.places B = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro U h
  have m : bad.touches U ⟨4,trivial⟩ :=
    h _ ⟨⟨8,.refl,by change (4 : Fin 5) ∈ s(4,2); simp⟩,trivial⟩
  have n : bad.touches U ⟨2,trivial⟩ :=
    h _ ⟨⟨8,.refl,by change (2 : Fin 5) ∈ s(4,2); simp⟩,trivial⟩
  have c : Continuous gauge := by unfold gauge;fun_prop
  have a : gauge (bad.point ⟨4,trivial⟩) < 0 := by
    change gauge (Grid.point (10,-1)) < 0
    norm_num [gauge,Grid.point]
  have b : 0 < gauge (bad.point ⟨2,trivial⟩) := by
    change 0 < gauge (Grid.point (2,1))
    norm_num [gauge,Grid.point]
  obtain ⟨x,i,j⟩ := mem_closure_iff.mp m _ (isOpen_lt c continuous_const) a
  obtain ⟨y,k,l⟩ := mem_closure_iff.mp n _ (isOpen_lt continuous_const c) b
  obtain ⟨z,g,e⟩ := U.connected.isPreconnected.intermediate_value j l c.continuousOn
    (show 0 ∈ Icc (gauge x) (gauge y) from ⟨le_of_lt i,le_of_lt k⟩)
  exact U.outside g (gauge_zero _ e)

theorem not_extendible : ¬bad.Admissible :=
  Representation.not_admissible ((unique_branch B).mpr rfl) no_place

end
end Xu.UGraph.Figure326
