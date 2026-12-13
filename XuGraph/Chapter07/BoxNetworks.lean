import XuGraph.Chapter07.BoxEdge
import XuGraph.Chapter01.FiniteProducts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype V] [Fintype E] [DecidableEq V]

def MaxConnected (G : UGraph V E) : Prop :=
  G.Simple ∧ G.vertexConnectivity = G.minDegree ∧ 0 < G.minDegree

theorem MaxConnected.edge (h : MaxConnected G) : G.edgeConnectivity = G.minDegree :=
  le_antisymm G.whitney_bounds.2 (h.2.1.symm.le.trans G.whitney_bounds.1)

theorem MaxConnected.connected (h : MaxConnected G) : G.Connected :=
  G.k_connected h.2.1.ge h.2.2

theorem MaxConnected.nontrivial (h : MaxConnected G) : Nontrivial V := by
  have i := Chain.connectivity_bound G.step
  change G.vertexConnectivity ≤ _ at i
  rw [h.2.1] at i
  exact Fintype.one_lt_card_iff_nontrivial.mp (by have := h.2.2; omega)

theorem degree_order (s : G.Simple) : G.minDegree + 1 ≤ G.order := by
  rw [← (equal_min G).1]
  exact out_lt (G.symmetric_simple s)

variable [Fintype W] [Fintype F] [DecidableEq W]

theorem product_min (G : UGraph V E) (H : UGraph W F) :
    (G.cartesian H).minDegree = G.minDegree + H.minDegree :=
  separate_sum G.symmetric H.symmetric G.degree H.degree _ (G.cartesian_degree H)

theorem MaxConnected.bound (a : MaxConnected G) (b : MaxConnected H) :
    G.minDegree + H.minDegree ≤ G.vertexConnectivity * H.order := by
  rw [a.2.1]
  have l := Nat.le_mul_of_pos_left H.minDegree a.2.2
  have h := Nat.mul_le_mul_left G.minDegree (degree_order b.1)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem MaxConnected.product (a : MaxConnected G) (b : MaxConnected H) :
    MaxConnected (G.cartesian H) := by
  haveI := a.nontrivial
  haveI := b.nontrivial
  refine ⟨a.1.cartesian b.1,?_,?_⟩
  · rw [vertex a.1 b.1 a.connected b.connected,product_min]
    apply min_eq_right
    exact le_min (a.bound b) (Nat.add_comm _ _ ▸ b.bound a)
  rw [product_min]
  exact Nat.add_pos_left a.2.2 _

theorem add_pair (a : MaxConnected G) (b : MaxConnected H) :
    (G.cartesian H).vertexConnectivity = G.vertexConnectivity + H.vertexConnectivity ∧
    (G.cartesian H).edgeConnectivity = G.edgeConnectivity + H.edgeConnectivity := by
  rw [(a.product b).2.1,(a.product b).edge,product_min,a.2.1,b.2.1,a.edge,b.edge]
  exact ⟨rfl,rfl⟩

universe r

structure Factor where
  nodes : Type r
  links : Type r
  [nv : Fintype nodes]
  [ne : Fintype links]
  [de : DecidableEq nodes]
  net : UGraph nodes links
  valid : MaxConnected net

attribute [instance] Factor.nv Factor.ne Factor.de

def Factor.join (X Y : Factor) : Factor where
  nodes := X.nodes × Y.nodes
  links := ProductEdges X.nodes Y.nodes X.links Y.links
  net := X.net.cartesian Y.net
  valid := X.valid.product Y.valid

theorem many (X : Factor) (Y : List Factor) :
    (Y.foldl Factor.join X).net.vertexConnectivity =
        ((X::Y).map fun Z => Z.net.vertexConnectivity).sum ∧
    (Y.foldl Factor.join X).net.edgeConnectivity =
        ((X::Y).map fun Z => Z.net.edgeConnectivity).sum := by
  induction Y generalizing X with
  | nil => simp only [List.foldl_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]; exact ⟨rfl,rfl⟩
  | cons Z Y ih =>
    obtain ⟨v,e⟩ := ih (X.join Z)
    have a : (X.join Z).net.vertexConnectivity =
        X.net.vertexConnectivity + Z.net.vertexConnectivity := (add_pair X.valid Z.valid).1
    have b : (X.join Z).net.edgeConnectivity =
        X.net.edgeConnectivity + Z.net.edgeConnectivity := (add_pair X.valid Z.valid).2
    simp only [List.map_cons,List.sum_cons,a,b,add_assoc] at v e
    exact ⟨v,e⟩

end Boxes

end
end Xu
