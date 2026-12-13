import XuGraph.Chapter05.LatinRectangle

namespace Xu.LatinFive
abbrev I := Fin 5

def initial : Fin 3 → I → I := ![![0,1,2,3,4],![2,3,1,4,0],![4,0,3,1,2]]

def lower : I → I := ![1,2,0,0,1]
def upper : I → I := ![3,4,4,2,3]
def row (flags : I → Bool) (j : I) := if flags j then upper j else lower j
def lastRows (flags : I → Bool) : I → I → I :=
  ![initial 0,initial 1,initial 2,row flags,row (fun j => !(flags j))]

def choices : Fin 4 → I → Bool :=
  ![![false,false,true,false,true],![false,true,false,true,true],
    ![true,false,true,false,false],![true,true,false,true,false]]

def solution (k : Fin 4) := lastRows (choices k)

theorem rectangle : LatinRectangle 5 initial := by
  refine ⟨Nat.card_fin _,by decide,le_rfl,?_,?_⟩ <;> unfold Function.Injective <;> decide +kernel

theorem valid (k : Fin 4) : LatinSquare (solution k) ∧ ExtendsRows (by decide) initial (solution k) := by
  refine ⟨⟨Nat.card_fin _,le_rfl,le_rfl,?_,?_⟩,fun i => funext fun j => ?_⟩
  · revert k
    unfold Function.Injective
    decide +kernel
  · revert k
    unfold Function.Injective
    decide +kernel
  revert k i j
  decide +kernel

theorem column_options (j x y : I) (d : x ≠ y)
    (u : ∀ i, initial i j ≠ x) (v : ∀ i, initial i j ≠ y) :
    ∃ b : Bool, (if b then upper j else lower j) = x ∧
      (if !b then upper j else lower j) = y := by
  revert j x y
  decide +kernel

theorem candidates (f : I → Bool) (i : Function.Injective (row f)) :
    ∃ k, ∀ j, choices k j = f j := by
  have h : ∀ a b c d e : Bool, Function.Injective (row ![a,b,c,d,e]) →
      ∃ k, ∀ j, choices k j = ![a,b,c,d,e] j := by
    unfold Function.Injective
    decide +kernel
  have eq : ![f 0,f 1,f 2,f 3,f 4] = f := by funext j;fin_cases j <;> rfl
  specialize h (f 0) (f 1) (f 2) (f 3) (f 4)
  rw [eq] at h
  exact h i

theorem listed {Q : I → I → I} (h : LatinSquare Q)
    (t : ExtendsRows (by decide) initial Q) : ∃ k, solution k = Q := by
  have a (i : Fin 3) (j : I) (l : I) (k : i.castLE (by decide) ≠ l) :
      initial i j ≠ Q l j := by
    rw [← t i]
    exact fun w => k (h.2.2.2.2 j w)
  have m (j) := column_options j (Q 3 j) (Q 4 j)
    (fun u => (show (3 : I) ≠ 4 from by decide) (h.2.2.2.2 j u))
    (fun i => a i j 3 (by fin_cases i <;> decide))
    (fun i => a i j 4 (by fin_cases i <;> decide))
  choose f u v using m
  have e : row f = Q 3 := funext u
  obtain ⟨k,s⟩ := candidates f (by rw [e];exact h.2.2.2.1 _)
  refine ⟨k,?_⟩
  unfold solution
  rw [show choices k = f from funext s]
  funext i
  fin_cases i
  · exact (t 0).symm
  · exact (t 1).symm
  · exact (t 2).symm
  · exact e
  exact funext v

theorem four : {Q : I → I → I | LatinSquare Q ∧ ExtendsRows (by decide) initial Q}.ncard = 4 := by
  have e : {Q : I → I → I | LatinSquare Q ∧ ExtendsRows (by decide) initial Q} =
      Set.range solution := by
    ext Q
    exact ⟨fun w => listed w.1 w.2,by rintro ⟨k,rfl⟩;exact valid k⟩
  have h : ∀ i j, (∀ v, solution i 3 v = solution j 3 v) → i = j := by decide +kernel
  have g : Function.Injective solution := fun i j r =>
    h i j (fun v => congrFun (congrFun r 3) v)
  rw [e,Set.ncard_range_of_injective g,Nat.card_fin]

end Xu.LatinFive
