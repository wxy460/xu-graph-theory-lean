import XuGraph.Chapter03.SpaceDrawing
import XuGraph.Chapter03.PlaneDegrees
import Mathlib.Algebra.Order.Floor.Div

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] {G : UGraph V E}

def layer {k : ℕ} (c : E → Fin k) (i : Fin k) := univ.filter fun e => c e = i

def PlanarLayers (G : UGraph V E) (k : ℕ) :=
  0 < k ∧ ∃ c : E → Fin k, ∀ i, (G.onEdges (layer c i)).Planar

theorem layers_exist (G : UGraph V E) : ∃ k, G.PlanarLayers k := by
  let c := (Fintype.equivFin E).toEmbedding.trans ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  refine ⟨_,Nat.succ_pos _,c,fun i => ?_⟩
  letI : Subsingleton ↥(layer c i) := ⟨fun a b =>
    Subtype.ext (c.injective ((mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm))⟩
  exact Space.planar_single _

def thickness (G : UGraph V E) := Nat.find (layers_exist G)

theorem layers_minimum (G : UGraph V E) : G.PlanarLayers G.thickness :=
  Nat.find_spec (layers_exist G)

omit [Fintype V] in
theorem Planar.one_layer (p : G.Planar) : G.PlanarLayers 1 := ⟨by decide,fun _ => 0,fun _ => p.onEdges _⟩

theorem PlanarLayers.le {k : ℕ} (h : G.PlanarLayers k) : G.thickness ≤ k :=
  Nat.find_min' (layers_exist G) h

theorem thickness_one (G : UGraph V E) : G.thickness = 1 ↔ G.Planar := by
  constructor
  · intro t
    have u := G.layers_minimum
    rw [t] at u
    obtain ⟨_,c,r⟩ := u
    have j : G.Spans (G.onEdges (layer c 0)) :=
      ⟨⟨fun e => ⟨e,mem_filter.mpr ⟨mem_univ _,Subsingleton.elim _ _⟩⟩,
        fun _ _ h => congrArg Subtype.val h⟩,fun _ => rfl⟩
    exact j.planar (r _)
  intro p
  exact le_antisymm p.one_layer.le G.layers_minimum.1

omit [Fintype V] in
theorem layer_sum {k : ℕ} (c : E → Fin k) :
    (∑ i, (G.onEdges (layer c i)).size) = G.size := by
  simp only [size,Fintype.card_coe,layer]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem thickness_bound (s : G.Simple) (n : 3 ≤ G.order) :
    G.size ⌈/⌉ (3*G.order-6) ≤ G.thickness := by
  obtain ⟨_,c,a⟩ := G.layers_minimum
  rw [ceilDiv_le_iff_le_mul (by omega)]
  have u (i : Fin G.thickness) : (G.onEdges (layer c i)).size ≤ 3*G.order-6 := by
    have h : (G.onEdges (layer c i)).size + 6 ≤ 3*G.order := (a i).edges (simple_on s _) n
    omega
  have b := sum_le_sum (s := univ) fun i _ => u i
  rwa [layer_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at b

theorem complete_thickness (h : G.Complete) (n : 3 ≤ G.order) :
    (G.order*(G.order-1)) ⌈/⌉ (6*G.order-12) ≤ G.thickness := by
  have b := thickness_bound h.1 n
  rw [ceilDiv_le_iff_le_mul (by omega)] at b
  rw [ceilDiv_le_iff_le_mul (by omega),← complete_edge_number h,
    show 6*G.order-12 = 2*(3*G.order-6) by omega,mul_assoc]
  exact Nat.mul_le_mul_left 2 b

theorem complete_rounding {n : ℕ} (l : 3 ≤ n) :
    (n*(n-1)) ⌈/⌉ (6*n-12) = (n+7)/6 := by
  have key : n*(n-1) = (n-2)*(n+1)+2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show 3+m-1 = m+2 by omega,show 3+m-2 = m+1 by omega];ring
  have t : 6*n-12 = (n-2)*6 := by omega
  apply le_antisymm
  · by_cases e : n = 3
    · subst n;decide
    rw [ceilDiv_le_iff_le_mul (by omega),t,mul_assoc,key]
    have u := Nat.mul_le_mul_left (n-2) (show n+1+1 ≤ 6*((n+7)/6) by omega)
    rw [mul_add _ (n+1),mul_one] at u
    omega
  let k := (n*(n-1)) ⌈/⌉ (6*n-12)
  have b : n*(n-1) ≤ (6*n-12)*k :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < 6*n-12)).mp le_rfl
  rw [key,t,mul_assoc] at b
  have c : n+1 < 6*k := by
    by_contra! h
    have := Nat.mul_le_mul_left (n-2) h
    omega
  change (n+7)/6 ≤ k
  omega

theorem complete_thickness_floor (h : G.Complete) (n : 3 ≤ G.order) :
    (G.order+7)/6 ≤ G.thickness := (complete_rounding n).symm.trans_le (complete_thickness h n)

end
end Xu.UGraph
