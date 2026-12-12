import XuGraph.Chapter01.EulerEndpoints
import XuGraph.Chapter01.BalancedOrientation

namespace Xu
open Finset
variable {V E F : Type*}

def DGraph.AlmostBalanced [Fintype E] [DecidableEq V] (D : DGraph V E) :=
  ∀ v, D.outDegree v ≤ D.inDegree v+1 ∧ D.inDegree v ≤ D.outDegree v+1

namespace UGraph
variable (G : UGraph V E)

def overlay (H : UGraph V F) : UGraph V (E ⊕ F) :=
  ⟨G.vertices,Sum.elim G.ends H.ends⟩

theorem overlay_connected (H : UGraph V F) (c : G.Connected) : (G.overlay H).Connected := by
  intro a b
  refine Relation.ReflTransGen.mono ?_ (c a b)
  rintro u v ⟨e,h⟩
  exact ⟨Sum.inl e,h⟩

variable [Fintype E] [DecidableEq V]

theorem overlay_degree [Fintype F] (H : UGraph V F) (v : V) :
    (G.overlay H).degree v = G.degree v + H.degree v := by
  rw [degree,Fintype.sum_sum_type]
  rfl

variable [Fintype V] {k : ℕ}

theorem odd_pairing (eq : #G.oddVertices = 2*k) :
    ∃ H : UGraph V (Fin k), ∀ v, H.degree v = if v ∈ G.oddVertices then 1 else 0 := by
  have card : Fintype.card (Fin k × Bool) = Fintype.card ↥G.oddVertices := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,eq,mul_comm]
  let f := Fintype.equivOfCardEq card
  let H : UGraph V (Fin k) :=
    ⟨G.vertices,fun i => s((f (i,true)).val,(f (i,false)).val)⟩
  refine ⟨H,?_⟩
  intro v
  let w (x : V) : ℕ := if x = v then 1 else 0
  calc
    H.degree v = ∑ p : Fin k × Bool, w (f p).val := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => (Fintype.sum_bool (fun b => w (f (i,b)).val)).symm
    _ = ∑ u : G.oddVertices, w u.val := Fintype.sum_equiv f _ _ (fun _ => rfl)
    _ = ∑ u ∈ G.oddVertices, w u :=
      (sum_subtype G.oddVertices (p := fun x => x ∈ G.oddVertices) (fun _ => Iff.rfl) w).symm
    _ = _ := sum_ite_eq' _ _ (fun _ => 1)

theorem repair_odd (eq : #G.oddVertices = 2*k) :
    ∃ H : UGraph V (Fin k), (G.overlay H).EvenGraph ∧ ∀ v, H.degree v ≤ 1 := by
  obtain ⟨H,d⟩ := G.odd_pairing eq
  refine ⟨H,?_,fun v => by rw [d];split <;> decide⟩
  intro v
  rw [overlay_degree,d]
  split
  · rename_i m
    exact Nat.even_add_one.mpr ((G.odd_mem v).mp m)
  rename_i m
  exact not_not.mp (mt (G.odd_mem v).mpr m)

theorem almost_balanced_orientation : ∃ D : DGraph V E, G.IsOrientation D ∧ D.AlmostBalanced := by
  have parity : Even #G.oddVertices := G.even_odd_degree_count
  obtain ⟨k,eq⟩ := parity
  obtain ⟨H,even,small⟩ := G.repair_odd (k := k) (by rw [eq,two_mul])
  obtain ⟨D,orient,bal⟩ := (G.overlay H).even_iff_balanced_orientation.mp even
  let A : DGraph V E := ⟨G.vertices,fun e => D.ends (.inl e)⟩
  let B : DGraph V (Fin k) := ⟨G.vertices,fun e => D.ends (.inr e)⟩
  have ah : A.underlying = G := UGraph.ext (funext fun e =>
    congrArg (fun K : UGraph V (E ⊕ Fin k) => K.ends (.inl e)) orient)
  have bh : B.underlying = H := UGraph.ext (funext fun e =>
    congrArg (fun K : UGraph V (E ⊕ Fin k) => K.ends (.inr e)) orient)
  refine ⟨A,ah,?_⟩
  intro v
  have n := small v
  rw [← bh,B.underlying_degree,DGraph.degree] at n
  have e : A.outDegree v + B.outDegree v = A.inDegree v + B.inDegree v := by
    have p := bal v
    rw [DGraph.BalancedAt,DGraph.outDegree,DGraph.inDegree,Fintype.sum_sum_type,
      Fintype.sum_sum_type] at p
    exact p
  omega

end UGraph
end Xu
