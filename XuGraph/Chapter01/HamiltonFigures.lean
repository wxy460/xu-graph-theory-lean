import XuGraph.Chapter01.PetersenDelete

namespace Xu.Hamilton
open UGraph

def herschel : UGraph (Fin 11) (Fin 18) :=
  ⟨inferInstance,![s(0,5),s(1,5),s(3,5),s(0,6),s(1,6),s(4,6),
    s(0,7),s(2,7),s(3,7),s(0,8),s(2,8),s(4,8),s(1,9),s(2,9),s(3,9),
    s(1,10),s(2,10),s(4,10)]⟩

theorem herschel_bipartite : herschel.Bipartite := by
  refine ⟨fun x => decide (x.val < 5),?_,?_⟩
  · intro b
    cases b
    · exact ⟨10,rfl⟩
    exact ⟨0,rfl⟩
  have edge : ∀ i, ∃ x y, herschel.ends i = s(x,y) ∧ x.val < 5 ∧ 5 ≤ y.val := by decide +kernel
  rintro x y ⟨i,h⟩
  obtain ⟨a,b,e,p,q⟩ := edge i
  rcases Sym2.eq_iff.mp (e.symm.trans h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [p,not_lt.mpr q]

theorem herschel_nonhamiltonian : herschel.order = 11 ∧ herschel.NonHamiltonian :=
  ⟨by decide,herschel.odd_bipartite herschel_bipartite ⟨5,by decide⟩⟩

def triangleJoin : SimpleGraph (Fin 9) where
  Adj x y := x ≠ y ∧ (x.val < 3 ∨ y.val < 3 ∨ (x.val < 6 ∧ y.val < 6))
  symm _ _ h := by grind
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev figure154 := asGraph triangleJoin

def black : Set (Fin 9) := {x | x.val < 3}

theorem black_count : black.ncard = 3 := by
  have eq : black = ({0,1,2} : Finset (Fin 9)) := by
    ext v
    simp [black]
    omega
  rw [eq,Set.ncard_coe_finset]
  decide

def region (x : {v // v ∉ black}) : Fin 4 := ⟨x.val.val-5,by omega⟩

theorem same_region (a b : {v // v ∉ black}) :
    (figure154.outsideSet black).r a b ↔ region a = region b := by
  constructor
  · intro r
    induction r with
    | refl => rfl
    | @tail u v _ step ih =>
      have h := (asGraph_adj triangleJoin _ _).mp step
      change u.val ≠ v.val ∧ (u.val.val < 3 ∨ v.val.val < 3 ∨
        (u.val.val < 6 ∧ v.val.val < 6)) at h
      have p : ¬u.val.val < 3 := u.property
      have q : ¬v.val.val < 3 := v.property
      exact ih.trans (Fin.ext (show u.val.val-5 = v.val.val-5 by omega))
  intro e
  by_cases same : a = b
  · subst b;exact .refl
  have n := mt Subtype.ext same
  have ne := mt Fin.ext n
  have eq : a.val.val-5 = b.val.val-5 := congrArg Fin.val e
  apply Relation.ReflTransGen.single
  apply (asGraph_adj triangleJoin a.val b.val).mpr
  exact ⟨n,.inr (.inr ⟨by omega,by omega⟩)⟩

theorem four_regions : figure154.componentsWithout black = 4 := by
  let f := Quotient.lift (s := figure154.outsideSet black) region
    (fun a b => (same_region a b).mp)
  have inj : Function.Injective f := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ a =>
      induction q using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound ((same_region a b).mpr h)
  have surj : Function.Surjective f := by
    intro i
    let v : Fin 9 := ⟨i.val + 5,by omega⟩
    have m : v ∉ black := show ¬i.val + 5 < 3 by omega
    refine ⟨Quotient.mk _ ⟨v,m⟩,Fin.ext ?_⟩
    exact Nat.add_sub_cancel _ _
  rw [componentsWithout,Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩),Nat.card_fin]

theorem figure154_nonhamiltonian : figure154.NonHamiltonian := by
  intro h
  have n := figure154.hamilton_delete h (S := black) ⟨0,by simp [black]⟩
  rw [four_regions,black_count] at n
  omega

theorem star_line_exception :
    ¬ (completeBipartite Unit (Fin 3)).Eulerian ∧
    HasCycle (completeBipartite Unit (Fin 3)).line := by
  constructor
  · rw [completeBipartite_euler]
    decide
  apply complete (by decide)
  intro e f ne
  exact ⟨ne,.inl (),by simp [Inc,completeBipartite],by simp [Inc,completeBipartite]⟩

end Xu.Hamilton
