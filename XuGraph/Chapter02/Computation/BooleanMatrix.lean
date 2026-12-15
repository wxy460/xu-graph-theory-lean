import XuGraph.Chapter02.Computation.Cook
import XuGraph.Chapter02.Computation.MatrixBits
import XuGraph.Chapter02.Computation.Fields

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}

abbrev LiteralTable := ℕ → ℕ → Bool → Prop

def packCNF (n m : ℕ) (u v : Word) := sep n ++ (sep m ++ (u ++ v))

def encodeCNF (n m : ℕ) (L : LiteralTable) : Word :=
  packCNF n m (grid n m (fun i j => L i j true)) (grid n m (fun i j => L i j false))

def positiveTable (x : Word) (n m : ℕ) := ((x.drop (n+1)).drop (m+1)).take (n*m)
def negativeTable (x : Word) (n m : ℕ) := ((x.drop (n+1)).drop (m+1)).drop (n*m)

def TableFormat (x : Word) (n m : ℕ) (u v : Word) :=
  u.length = n*m ∧ v.length = n*m ∧ packCNF n m u v = x

def readTable (u v : Word) (m : ℕ) : LiteralTable :=
  fun i j b => if b then cell u m i j else cell v m i j

def cnfLanguage : Problem :=
  {x | ∃ (n m : ℕ) (L : LiteralTable), encodeCNF n m L = x ∧ ∃ w, Satisfied n m L w}

theorem unpack_CNF {x u v : Word} (h : TableFormat x n m u v) :
    field x 0 = n ∧ field x 1 = m ∧ positiveTable x n m = u ∧ negativeTable x n m = v ∧
      m ≤ x.length := by
  obtain ⟨a,_,rfl⟩ := h
  have z (k : ℕ) (w : Word) : (sep k ++ w).drop (k+1) = w := by
    rw [show k+1 = (sep k).length by simp [sep],List.drop_left]
  simp only [packCNF,positiveTable,negativeTable,field_zero,field_succ,z,← a,List.take_left,
    List.drop_left,true_and,List.length_append]
  simp [sep,add_assoc]
  omega

theorem encoded_CNF {x : Word} {L : LiteralTable} (h : encodeCNF n m L = x) :
    TableFormat x n m (grid n m (fun i j => L i j true)) (grid n m (fun i j => L i j false)) :=
  ⟨grid_length _ _ _,grid_length _ _ _,h⟩

theorem read_CNF (L : LiteralTable) (w : Valuation) :
    Satisfied n m (readTable (grid n m (fun i j => L i j true))
      (grid n m (fun i j => L i j false)) m) w ↔ Satisfied n m L w := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  cases w j <;> simpa only [readTable,if_true,Bool.false_eq_true,if_false] using
    (grid_cell (R := fun i j => L i j _) hi hj)

theorem cnf_iff (x : Word) :
    x ∈ cnfLanguage ↔
    let n := field x 0
    let m := field x 1
    let a := positiveTable x n m
    let b := negativeTable x n m
    TableFormat x n m a b ∧ ∃ w, Satisfied n m (readTable a b m) w := by
  constructor
  · rintro ⟨n,m,L,rfl,w,d⟩
    have h := encoded_CNF (L := L) (n := n) (m := m) rfl
    obtain ⟨e,t,a,b,_⟩ := unpack_CNF h
    simp only [e,t,a,b]
    exact ⟨h,w,(read_CNF L w).mpr d⟩
  intro d
  let k := field x 0
  let l := field x 1
  let a := positiveTable x k l
  let b := negativeTable x k l
  obtain ⟨⟨u,v,g⟩,hw⟩ := d
  refine ⟨k,l,readTable a b l,?_,hw⟩
  have t (s : Word) (e : s.length = k*l) : grid k l (cell s l) = s :=
    grid_ext (by simp) e fun _ hi _ hj => grid_cell hi hj
  simpa only [encodeCNF,readTable,if_true,Bool.false_eq_true,if_false,t a u,t b v] using g

theorem Query.table {L : Literals Word} (h : Query original L) {u v : Word → ℕ} (l : Num original u)
    (m : Num original v) (b : Bool) :
    Calc original (fun x => grid (u x) (v x) (fun i j => L x i j b)) := by
  apply l.gridOf m (R := fun x i j => L x i j b)
  intro B Δ r e i j hi hj _ _
  exact h e ((input.length.up e).eq (fun y => (e.size y).symm)) hi hj b

theorem Num.packCNFOf (l : Num Γ u) (m : Num Γ v) (h : Calc Γ f) (d : Calc Γ g) :
    Calc Γ (fun x => packCNF (u x) (v x) (f x) (g x)) :=
  l.sepOf.append (m.sepOf.append (h.append d))

theorem cnf_hard : NPHard cnfLanguage := by
  intro L h
  obtain ⟨p,q,l,a,c⟩ := cook h
  have n := input.length.poly p
  have m := input.length.poly q
  refine ⟨fun x => encodeCNF (p.eval x.length) (q.eval x.length) (l x),
    (n.packCNFOf m (a.table n m true) (a.table n m false)).machine,fun x => ?_⟩
  rw [c,cnf_iff]
  have t := encoded_CNF (n := p.eval x.length) (m := q.eval x.length) (L := l x) rfl
  obtain ⟨i,j,y,z,_⟩ := unpack_CNF t
  simp only [i,j,y,z,read_CNF,t,true_and]

end

end Xu.Complexity.Stack
