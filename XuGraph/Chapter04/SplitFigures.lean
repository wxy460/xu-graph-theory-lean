import XuGraph.Chapter04.SearchAway
import XuGraph.Chapter04.Figure43

namespace Xu
open Finset

namespace DGraph
variable {V E : Type*} (D : DGraph V E)

def bothOrientations : DGraph V (E × Bool) :=
  ⟨D.vertices,fun (e,b) => if b then (D.ends e).swap else D.ends e⟩

theorem both_avoiding (x y : V) (S : Finset V) :
    Chain.Avoiding D.bothOrientations.step S x y ↔ Chain.Avoiding D.underlying.step S x y := by
  have t (a b : V) : (∃ e, D.bothOrientations.step e a b) ↔ ∃ e, D.underlying.step e a b := by
    change D.bothOrientations.Arc a b ↔ D.underlying.Adj a b
    rw [D.underlying_adj]
    constructor
    · rintro ⟨⟨e,r⟩,h⟩
      cases r
      · exact .inl ⟨e,h⟩
      exact .inr ⟨e,congrArg Prod.swap (show (D.ends e).swap = _ from h)⟩
    rintro (⟨e,i⟩|⟨e,i⟩)
    · exact ⟨(e,false),i⟩
    exact ⟨(e,true),congrArg Prod.swap i⟩
  unfold Chain.Avoiding
  simp_rw [t]

theorem both_blocking [DecidableEq V] [Fintype V] [Fintype E] {x y : V} {S : Finset V} :
    S ∈ D.bothOrientations.blockingSets x y ↔ Chain.Separator D.underlying.step x y S := by
  rw [DGraph.blocking_iff]
  by_cases i : x ∈ S
  · simp [Chain.Separator,i]
  by_cases j : y ∈ S
  · simp [Chain.Separator,j]
  rw [Chain.separator_iff i j,Chain.separator_iff i j,D.both_avoiding]

variable {n m : ℕ} (H : DGraph (Fin n) (Fin m))

def splitPairs (S : Finset (Fin n)) :=
  (List.finRange m).map (fun e =>
    ((H.tail e).val + if H.tail e ∈ S then n else 0,(H.head e).val)) ++
  ((List.finRange n).filter (· ∈ S)).map (fun v => (v.val,n+v.val))

def splitIndex (S : Finset (Fin n)) : Fin n ⊕ (↑S : Set (Fin n)) → ℕ :=
  Sum.elim Fin.val (fun v => n+v.val.val)

theorem splitPairs_iff (S : Finset (Fin n)) (a : ℕ × ℕ) :
    a ∈ H.splitPairs S ↔ ∃ e, a = ((H.splitAt ↑S).ends e).map (splitIndex S) (splitIndex S) := by
  have ext (e : Fin m) : ((H.splitAt ↑S).ends (.inr e)).map (splitIndex S) (splitIndex S) =
      ((H.tail e).val + if H.tail e ∈ S then n else 0,(H.head e).val) := by
    by_cases t : H.tail e ∈ S <;> simp [splitAt,outlet,t,splitIndex,add_comm]
  have int (v : (↑S : Set (Fin n))) :
      ((H.splitAt ↑S).ends (.inl v)).map (splitIndex S) (splitIndex S) = (v.val.val,n+v.val.val) := rfl
  simp only [splitPairs,List.mem_append,List.mem_map,List.mem_finRange,true_and,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨e,rfl⟩|⟨v,t,rfl⟩)
    · exact ⟨.inr e,(ext e).symm⟩
    exact ⟨.inl ⟨v,t⟩,rfl⟩
  rintro ⟨v|e,rfl⟩
  · exact .inr ⟨v.val,v.property,(int v).symm⟩
  exact .inl ⟨e,(ext e).symm⟩

end DGraph

namespace Figure45
abbrev D := Figure43.D
def S : Finset (Fin 8) := {1,2}
def U : Finset (Fin 8) := {1,2,3}
end Figure45

namespace Figure46
def D : DGraph (Fin 6) (Fin 11) :=
  ⟨inferInstance,![(0,1),(1,0),(0,2),(3,0),(2,1),(3,2),(3,5),(3,4),(4,1),(4,5),(5,4)]⟩

theorem split : D.splitPairs {0} =
    [(6,1),(1,0),(6,2),(3,0),(2,1),(3,2),(3,5),(3,4),(4,1),(4,5),(5,4),(0,6)] := by decide +kernel
end Figure46

namespace Figure47
def D : DGraph (Fin 6) (Fin 10) :=
  ⟨inferInstance,![(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(4,1),(3,5),(4,5)]⟩

def I : Finset (Fin 6) := {1,2,3,4}

theorem split : D.splitPairs I =
    [(0,1),(0,2),(7,2),(7,3),(7,4),(8,4),(9,4),(10,1),(9,5),(10,5),
      (1,7),(2,8),(3,9),(4,10)] := by decide +kernel

def top : D.DirectedWalk 0 5 := .cons 0 (y := 1) rfl
  (.cons 3 (y := 3) rfl (.cons 8 rfl (.nil 5)))
def bottom : D.DirectedWalk 0 5 := .cons 1 (y := 2) rfl
  (.cons 5 (y := 4) rfl (.cons 9 rfl (.nil 5)))

theorem routes : Chain.InnerPaths D.step 0 5 2 := by
  have m : top ≠ bottom := fun h => (by decide : top.edges ≠ bottom.edges) (congrArg _ h)
  have t : top.InternallyDisjoint bottom := by unfold Chain.InternallyDisjoint;decide
  have a : top.Path := by unfold Chain.Path Chain.Trail;decide
  have b : bottom.Path := by unfold Chain.Path Chain.Trail;decide
  exact ⟨[top,bottom],rfl,by simp [m],by simp [t],by simp [a,b]⟩

end Figure47
end Xu
