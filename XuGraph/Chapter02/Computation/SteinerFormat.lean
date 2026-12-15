import XuGraph.Chapter02.Computation.Fields
import XuGraph.Chapter02.Computation.GraphBits
import XuGraph.Chapter02.Computation.TreeBounds

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def graphPart (w : Word) (n : ℕ) := (w.drop (n+1)).take (n*n)

def terminalPart (w : Word) (n : ℕ) := ((w.drop (n+1)).drop (n*n)).take n

def boundPart (w : Word) (n : ℕ) := (((w.drop (n+1)).drop (n*n)).drop n).length

def packTree (n : ℕ) (x z : Word) (k : ℕ) := sep n ++ (x ++ (z ++ unary k))

def flags (S : Set (Fin n)) := (List.finRange n).map fun v => bit (v ∈ S)

@[simp] theorem flags_length (S : Set (Fin n)) : (flags S).length = n := by simp [flags]

theorem flag_iff {S : Set (Fin n)} (a : Fin n) : (flags S)[a.val]? = some true ↔ a ∈ S := by
  rw [flags,List.getElem?_map,List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  change some (bit (a ∈ S)) = some true ↔ a ∈ S
  simp

theorem flags_of_word {z : Word} (a : z.length = n) :
    flags {v : Fin n | z[v.val]? = some true} = z := by
  apply word_ext (by simp [a])
  intro i hi
  rw [flags_length] at hi
  exact flag_iff (S := {v : Fin n | z[v.val]? = some true}) ⟨i,hi⟩

theorem pack_steiner (G : UGraph (Fin n) (Fin m)) (S : Set (Fin n)) (k : ℕ) :
    encodeSteiner G S k = packTree n (encodeGraph G) (flags S) k := by
  change sep n ++ encodeGraph G ++ flags S ++ unary k = _
  rw [packTree,List.append_assoc,List.append_assoc]

@[simp] theorem sep_length (n : ℕ) : (sep n).length = n+1 := by simp [sep]

theorem unpack_steiner (G : UGraph (Fin n) (Fin m)) (S : Set (Fin n)) (k : ℕ) :
    let w := encodeSteiner G S k
    field w 0 = n ∧ graphPart w n = encodeGraph G ∧ terminalPart w n = flags S ∧
      boundPart w n = k ∧ (k+1)*n ≤ w.length^2 := by
  rw [pack_steiner]
  dsimp only [packTree,graphPart,terminalPart,boundPart]
  have a (w : Word) : (sep n ++ w).drop (n+1) = w := by
    rw [← sep_length,List.drop_left]
  have b (w : Word) : (encodeGraph G ++ w).drop (n*n) = w := by
    rw [← graph_length G,List.drop_left]
  have c : (flags S ++ unary k).drop n = unary k := by
    exact (congrArg (fun i => (flags S ++ unary k).drop i) (flags_length S).symm).trans
      List.drop_left
  rw [field_zero,a,b,c,unary_length]
  refine ⟨rfl,?_,?_,rfl,?_⟩
  · rw [← graph_length G,List.take_left]
  · exact (congrArg (fun i => (flags S ++ unary k).take i) (flags_length S).symm).trans
      List.take_left
  simp only [List.length_append,sep_length,graph_length,flags_length,unary_length,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem Calc.graphPartOf (a : Calc Γ f) (l : Num Γ u) :
    Calc Γ (fun x => graphPart (f x) (u x)) := (a.drop l.succ).take (l.mul l)

theorem Calc.terminalsOf (a : Calc Γ f) (l : Num Γ u) :
    Calc Γ (fun x => terminalPart (f x) (u x)) :=
  ((a.drop l.succ).drop (l.mul l)).take l

theorem Calc.boundOf (a : Calc Γ f) (l : Num Γ u) :
    Num Γ (fun x => boundPart (f x) (u x)) :=
  (((a.drop l.succ).drop (l.mul l)).drop l).length

theorem Num.packOf (a : Num Γ u) (b : Calc Γ f) (c : Calc Γ g) (d : Num Γ v) :
    Calc Γ (fun x => packTree (u x) (f x) (g x) (v x)) :=
  a.sepOf.append (b.append (c.append d.word))


end

end Xu.Complexity.Stack
