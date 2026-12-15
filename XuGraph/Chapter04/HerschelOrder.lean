import XuGraph.Chapter04.TutteContraction
import XuGraph.Chapter03.ShortPlaneLift
import XuGraph.Chapter03.Tait

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

theorem tetrahedron [Fintype V] (t : G.KConnected 3) (p : G.order < 5) :
    G.Hamiltonian := by
  have c := G.three_connected.mp t
  have lo := c.1
  have every : ∀ a b, a ≠ b → G.Adj a b := by
    intro a b d
    by_contra q
    obtain ⟨T,r,j⟩ := Chain.absent_separator (R := G.step) d q
    have le : G.order - 2 ≥ 3 := t.trans
      ((Chain.Disconnects.bound (S := T) ⟨_,_,r⟩).trans j.le)
    omega
  have sz : Fintype.card V = 4 := show G.order = 4 by omega
  let f := (Fintype.equivFinOfCardEq sz).symm
  let g (i : ℕ) := f (Fin.ofNat 4 i)
  have l : Labelling 4 g := by
    constructor
    · intro i hi j hj e
      have m := congrArg Fin.val (f.injective e)
      simpa [Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using m
    intro a
    obtain ⟨i,rfl⟩ := f.surjective a
    exact ⟨i.val,i.isLt,congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩
  let s : Links := [(0,1),(1,2),(2,3),(3,0)]
  have r : Known G g s := by
    intro e h
    have ok : e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 := by
      exact (by decide : ∀ v ∈ ([(0,1),(1,2),(2,3),(3,0)] : Links),
        v.1 < 4 ∧ v.2 < 4 ∧ v.1 ≠ v.2) _ h
    exact every _ _ fun k => ok.2.2 (l.one _ ok.1 _ ok.2.1 k)
  exact l.tour r c (p := [1,2,3]) (by decide)

theorem small (n : ℕ) :
    ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V] [Finite E],
      G.order < n → G.order ≤ 10 → G.KConnected 3 → G.Planar → G.Hamiltonian := by
  induction n with
  | zero => intro _ _ _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E G _ _ b hi t p
    by_cases lo : 5 ≤ G.order
    · obtain ⟨e,x,y,d,h,k⟩ := G.tutte_contraction t lo
      have lt : (G.contractEdge e d h).order < G.order :=
        Fintype.card_subtype_lt (x := y) (p := (· ≠ y)) (fun m => m rfl)
      exact lift (G.three_connected.mp t) p lo hi d h
        ((G.contractEdge e d h).three_connected.mp k)
        (ih _ (by omega) (by omega) k (p.contract d h))
    exact tetrahedron t (by omega)

end ShortPlane

theorem ThreeConnected.hamilton_ten [Fintype V] [Finite E] (c : G.ThreeConnected)
    (p : G.Planar) (hi : G.order ≤ 10) : G.Hamiltonian :=
  ShortPlane.small 11 G (by omega) hi (G.three_connected.mpr c) p

theorem herschel_minimum [Fintype V] [Finite E] (c : G.ThreeConnected) (p : G.Planar)
    (t : G.NonHamiltonian) : Hamilton.herschel.order ≤ G.order := by
  rw [Grid.herschel_example.2.2.1]
  exact le_of_not_gt fun h => t (c.hamilton_ten p (by omega))

theorem tait_twelve [Fintype V] [Fintype E] [DecidableEq V] (h : TaitCounterexample G) :
    12 ≤ G.order := by
  obtain ⟨_,d,c,p,t⟩ := h
  have n := herschel_minimum c p t
  rw [Grid.herschel_example.2.2.1] at n
  obtain ⟨k,hk⟩ := G.odd_regular_even_order (by decide : Odd 3) d
  omega

end Xu.UGraph
