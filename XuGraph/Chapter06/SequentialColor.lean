import XuGraph.Chapter06.Grotzsch
import XuGraph.Chapter06.Chvatal
import XuGraph.Chapter03.OuterBlocks

namespace Xu
namespace UGraph
variable {V E : Type*} {G : UGraph V E}

def FirstFit [LinearOrder V] {k : ℕ} (G : UGraph V E) (c : V → Fin k) :=
  G.Proper k c ∧ ∀ x i, i < c x → ∃ y, y < x ∧ G.Adj x y ∧ c y = i

theorem distance_by_layers (z : V) (d : V → ℕ) (a : d z = 0)
    (b : ∀ x y, G.Adj x y → d x ≤ d y + 1)
    (t : ∀ x, x ≠ z → ∃ y, G.Adj x y ∧ d y < d x) (x : V) :
    G.distance z x = d x := by
  rw [G.distance_symm]
  have q (u v : V) (p : G.Walk u v) : d u ≤ d v + p.length := by
    induction p with
    | nil => exact Nat.le_add_right _ _
    | @cons x y w e r p ih =>
      have := b x y ⟨e,r⟩
      change d x ≤ d w + (p.length+1)
      omega
  refine le_antisymm (Chain.distance_le_iff.mpr ?_)
    (le_iInf fun p => ENat.coe_le_coe.mpr (by simpa [a] using q x z p))
  induction x using WellFounded.induction (measure d).wf with
  | h x ih =>
    by_cases u : x = z
    · subst x
      exact ⟨.nil _,Nat.zero_le _⟩
    obtain ⟨y,⟨e,r⟩,l⟩ := t x u
    obtain ⟨p,k⟩ := ih y l
    exact ⟨.cons e r p,show p.length+1 ≤ d x by omega⟩

end UGraph

set_option synthInstance.maxSize 2048
namespace Chvatal

theorem sequential : graph.FirstFit firstFit := by
  refine ⟨proper,?_⟩
  simp_rw [← valid]
  decide +kernel

end Chvatal

namespace Grotzsch

theorem sequential : graph.FirstFit firstFit := by
  refine ⟨proper,?_⟩
  simp_rw [← valid]
  decide +kernel

theorem difference : paper 3 = 2 ∧ firstFit 3 = 1 ∧
    (∀ j : Fin 11, j < 3 → paper j = firstFit j) ∧ ¬graph.FirstFit paper := by
  refine ⟨rfl,rfl,by decide,fun h => ?_⟩
  have q := h.2 3 1 (by decide)
  simp_rw [← valid] at q
  exact (by decide +kernel : ¬ ∃ y, y < (3:Fin 11) ∧ y ∈ neighbors 3 ∧ paper y = 1) q

def layer : Fin 11 → ℕ := ![0,0,3,3,3,2,2,2,1,1,0]

def kept : Set (Fin 11) := {x | 2 ≤ x.val}
theorem kept_top : 10 ∈ kept := by change 2 ≤ (10 : Fin 11).val;decide

noncomputable abbrev H := graph.onVerts (show kept.Nonempty from ⟨10,kept_top⟩)

theorem distances (i : kept) : H.distance ⟨10,kept_top⟩ i = layer i.val := by
  have lo : ∀ x y : Fin 11, 2 ≤ x.val → 2 ≤ y.val → y ∈ neighbors x → layer x ≤ layer y + 1 := by
    decide +kernel
  have hi : ∀ x : Fin 11, 2 ≤ x.val → x ≠ 10 → ∃ y : Fin 11, 2 ≤ y.val ∧ y ∈ neighbors x ∧ layer y < layer x := by
    decide +kernel
  refine UGraph.distance_by_layers _ (fun x : kept => layer x.val) rfl ?_ ?_ _
  · intro x y e
    exact lo x.val y.val x.property y.property ((valid _ _).mpr ((graph.onVerts_adj _ _ _).mp e))
  intro x n
  obtain ⟨y,k,j,t⟩ := hi x.val x.property (fun h => n (Subtype.ext h))
  exact ⟨⟨y,k⟩,(graph.onVerts_adj _ _ _).mpr ((valid _ _).mp j),t⟩

theorem order : (∀ i j : Fin 11, 2 ≤ i.val → i < j → layer j ≤ layer i) ∧
    (∀ i : Fin 11, i < 10 → ∃ j, i < j ∧ graph.Adj i j) ∧
    (∀ i : Fin 11, i.val < 2 → i ∉ kept) := by
  simp_rw [← valid]
  change _ ∧ _ ∧ ∀ i : Fin 11, i.val < 2 → ¬2 ≤ i.val
  decide +kernel

end Grotzsch
end Xu
