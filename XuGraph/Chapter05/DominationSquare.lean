import XuGraph.Chapter05.DominationProduct
import XuGraph.Chapter01.WalkExamples

namespace Xu
open Set

theorem UGraph.domination_volume {V E : Type*} [Finite V] {G : UGraph V E}
    {k : ℕ} {f : V → Fin k → V} (b : ∀ x y : V, x = y ∨ G.Adj x y → ∃ i, f y i = x) :
    Nat.card V ≤ G.dominationNumber * k := by
  obtain ⟨S,h,n⟩ := G.dominates_min
  have a : Function.Surjective (fun p : S × Fin k => f p.1 p.2) := by
    intro x
    obtain ⟨y,m,r⟩ := UGraph.dominating_iff.mp h x
    obtain ⟨i,t⟩ := b x y r
    exact ⟨(⟨y,m⟩,i),t⟩
  simpa only [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq,n] using Nat.card_le_card_of_surjective _ a

namespace DominationSquare
open UGraph
abbrev I := Fin 4
abbrev C := cycleGraph 3
abbrev P := C.cartesian C
def chosen : Finset (I × I) := {(0,0),(1,2),(2,0),(3,2)}
def around (x : I) : Fin 3 → I := ![x,x+1,x-1]
def closed (p : I × I) : Fin 5 → I × I :=
  ![p,(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)]

theorem adj (x y : I) : C.Adj x y ↔ x + 1 = y ∨ y + 1 = x := by
  simp only [C,cycleGraph,Adj,Sym2.eq_iff]
  grind

theorem base : C.dominationNumber = 2 := by
  have a : C.Dominating (↑({0,2} : Finset I)) := by
    rw [dominating_iff]
    simp only [adj,Finset.mem_coe]
    decide +kernel
  have b := a.bound
  rw [ncard_coe_finset,show ({0,2} : Finset I).card = 2 from by decide] at b
  have v := domination_volume (G := C) (f := around) (by simp only [adj];decide +kernel)
  rw [Nat.card_fin] at v
  omega

theorem product_dom : P.Dominating chosen := by
  rw [dominating_iff]
  simp only [P,cartesian_adj,adj,Finset.mem_coe]
  decide +kernel

theorem product : P.dominationNumber = 4 := by
  have b := product_dom.bound
  rw [ncard_coe_finset,show chosen.card = 4 from by decide] at b
  have v := domination_volume (G := P) (f := closed)
    (by simp only [P,cartesian_adj,adj];decide +kernel)
  rw [Nat.card_prod,Nat.card_fin] at v
  omega

theorem no_packing (A : Set I) (k : C.Packing A) : A.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  intro x i y j
  have w : ∀ a b : I, ∃ z, (a = z ∨ C.Adj a z) ∧ (b = z ∨ C.Adj b z) := by
    simp only [adj]
    decide +kernel
  obtain ⟨z,p,q⟩ := w x y
  exact k x i y j z p q

theorem sharp : P.dominationNumber = C.dominationNumber * C.dominationNumber := by
  rw [product,base]

end DominationSquare
end Xu
