import XuGraph.Chapter01.ThirdPower
import XuGraph.Chapter01.SlowTournaments

namespace Xu.TournamentPowers
open Matrices

def Realized (n k : ℕ) := ∃ (V E : Type) (_ : Fintype V) (D : DGraph V E),
  D.order = n ∧ D.Tournament ∧ D.Primitive ∧ D.exponent = k

variable {n k : ℕ}

def can (f : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0, i, j => decide (i = j)
  | k+1, i, j => (List.finRange n).any fun x => f i x && can f k x j

def full (f : Fin n → Fin n → Bool) (k : ℕ) :=
  (List.finRange n).all fun x => (List.finRange n).all (can f k x)

variable [NeZero n]

theorem can_iff (f : Fin n → Fin n → Bool) (k : ℕ) (x y : Fin n) :
    can f k x y = true ↔ (diagram f).WalkAt x y k := by
  induction k generalizing x with
  | zero => simp [can,DGraph.walk_zero_iff]
  | succ k ih => simp [can,DGraph.walk_succ,diagram_arc,ih]

theorem full_iff (f : Fin n → Fin n → Bool) (k : ℕ) :
    full f k = true ↔ (diagram f).AllAt k := by
  simp [full,DGraph.AllAt,can_iff]

theorem witness (f : Fin n → Fin n → Bool) (p : 0 < k)
    (asym : ∀ i j, f i j = true → f j i ≠ true)
    (conn : ∀ i j, i ≠ j → f i j = true ∨ f j i = true)
    (a : full f k = true) (b : full f (k-1) = false) :
    (diagram f).Tournament ∧ (diagram f).Primitive ∧ (diagram f).exponent = k := by
  have h := (full_iff _ _).mp a
  exact ⟨diagram_tournament _ asym conn,⟨k,p,h⟩,
    (diagram f).exponent_eq p h (fun _ h' => Bool.false_ne_true (b.symm.trans ((full_iff _ _).mpr h')))⟩

theorem realizes {f : Fin n → Fin n → Bool}
    (h : (diagram f).Tournament ∧ (diagram f).Primitive ∧ (diagram f).exponent = k) :
    Realized n k := ⟨_,_,inferInstance,diagram f,Fintype.card_fin _,h⟩

def sixThree : Matrix (Fin 6) (Fin 6) Bool :=
  !![false,true,true,false,false,false;
     false,false,false,false,true,true;
     false,true,false,true,false,true;
     true,true,false,false,true,false;
     true,false,true,false,false,true;
     true,false,false,true,false,false]

theorem six_counterexample : (diagram sixThree).Tournament ∧
    (diagram sixThree).Primitive ∧ (diagram sixThree).exponent = 3 := by
  apply witness <;> decide +kernel

def fiveFour : Matrix (Fin 5) (Fin 5) Bool :=
  !![false,false,false,false,true;
     true,false,false,true,false;
     true,true,false,false,false;
     true,false,true,false,false;
     false,true,true,true,false]

def fiveSix : Matrix (Fin 5) (Fin 5) Bool :=
  !![false,false,false,false,true;
     true,false,false,false,false;
     true,true,false,false,false;
     true,true,true,false,false;
     false,true,true,true,false]

def sixFive : Matrix (Fin 6) (Fin 6) Bool :=
  !![false,false,false,false,false,true;
     true,false,false,true,false,false;
     true,true,false,false,false,false;
     true,false,true,false,false,false;
     true,true,true,true,false,false;
     false,true,true,true,true,false]

theorem five_four : Realized 5 4 := by
  apply realizes (f := fiveFour)
  apply witness <;> decide +kernel

theorem five_six : Realized 5 6 := by
  apply realizes (f := fiveSix)
  apply witness <;> decide +kernel

theorem six_five : Realized 6 5 := by
  apply realizes (f := sixFive)
  apply witness <;> decide +kernel

def chords (a b c d e : Bool) : Matrix (Fin 5) (Fin 5) Bool :=
  !![false,true,a,!d,false;
     false,false,true,b,!e;
     !a,false,false,true,c;
     d,!b,false,false,true;
     true,e,!c,false,false]

set_option maxHeartbeats 1200000 in
theorem chords_four : ∀ a b c d e : Bool,
    full (chords a b c d e) 5 = true → full (chords a b c d e) 4 = true := by
  decide +kernel

end Xu.TournamentPowers
