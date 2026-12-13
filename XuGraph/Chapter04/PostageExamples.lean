import XuGraph.Chapter04.PostalExamples
import XuGraph.Chapter04.LightestShipments

namespace Xu.Figure423
open Finset DGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def first : D.Shipment :=
  ⟨2,0,.cons 2 (y := 3) rfl (.cons 3 (y := 4) rfl (.cons 7 rfl (.nil _))),by
    simp [Chain.Simple,Chain.vertices]⟩

def second : D.Shipment :=
  ⟨2,4,.cons 2 (y := 3) rfl (.cons 3 rfl (.nil _)),by simp [Chain.Simple,Chain.vertices]⟩

def third : D.Shipment :=
  ⟨3,4,.cons 3 rfl (.nil _),by simp [Chain.Simple,Chain.vertices]⟩

def paths := [first,second,third]

theorem partition : D.MeetsDemand paths ∧ (∀ e, (D.cargo paths).count e = n e) ∧
    paths.length = D.postalDemand ∧
    paths.map (fun t => (t.path.edges.map w).sum) = [8,6,2] := by
  unfold MeetsDemand
  decide +kernel

theorem least : ∀ L, D.MeetsDemand L →
    D.shippingCost (fun i => ↑(w i)) paths ≤ D.shippingCost (fun i => ↑(w i)) L := by
  obtain ⟨p,_,_,a,_⟩ := result.2.2.2.2
  have s := D.post_strong ⟨0,p,a.1⟩
  have pos : ∀ i, (0 : ℝ) < w i := fun i => Nat.cast_pos.mpr ((by decide : ∀ i, 0 < w i) i)
  apply (D.cheapest_routes_iff s pos paths partition.1).mp
  rw [show (fun i => (D.cargo paths).count i) = n from funext partition.2.1]
  exact D.copies_optimal s pos result.1 n (fun _ => rfl)

theorem overlap (m : Fin 9 → ℕ) (b : (D.postalCopies m).Balanced) : 2 ≤ m 2 := by
  have a : (D.postalCopies m).outDegree 2 = (D.postalCopies m).inDegree 2 := b 2
  rw [(D.duplicate_degrees m _).1,(D.duplicate_degrees m _).2] at a
  have f : ∀ i, D.tail i = 2 ↔ i = 2 := by decide
  simp only [f,sum_ite_eq',mem_univ,if_true,show D.outDegree 2 = 1 by decide,
    show D.inDegree 2 = 3 by decide] at a
  omega

theorem not_disjoint (L : List D.Shipment) (h : D.MeetsDemand L) :
    ¬(D.cargo L).Nodup := fun n =>
  (show ¬ (2 : ℕ) ≤ 1 by decide) ((overlap _ (D.copies_from_routes L h.1 h.2)).trans
    (List.nodup_iff_count_le_one.mp n 2))

def short := [third,third,third]

theorem wrong_counts : short.length = D.postalDemand ∧
    (∀ p ∈ short, 0 < D.rho p.start ∧ D.rho p.stop < 0) ∧
    ((D.cargo short).map w).sum = 6 ∧ ¬ D.MeetsDemand short ∧
    ¬(D.postalCopies fun e => (D.cargo short).count e).Balanced := by
  unfold MeetsDemand Balanced BalancedAt
  decide +kernel

theorem shortest_any (q : D.Shipment) (x : 0 < D.rho q.start) (y : D.rho q.stop < 0) :
    2 ≤ q.path.pathWeight (fun i => (w i : ℝ)) := by
  let u : Fin 5 → ℕ := ![2,0,0,0,2]
  have a : ∀ i, u (D.head i) ≤ u (D.tail i) + w i := by decide +kernel
  have k : ∀ v, 0 < D.rho v → u v = 0 := by decide +kernel
  have t : ∀ v, D.rho v < 0 → u v = 2 := by decide +kernel
  have le := D.potential_lower (fun _ => True) (fun i => ↑(w i)) (π := fun v => ↑(u v))
    (fun e _ => by dsimp only;exact_mod_cast a e) q.path (fun _ _ => trivial)
  simpa only [k _ x,t _ y,Nat.cast_ofNat,Nat.cast_zero,zero_add] using le

end Xu.Figure423
