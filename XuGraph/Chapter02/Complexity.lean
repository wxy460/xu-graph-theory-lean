import XuGraph.Chapter01.Hamilton
import Mathlib.Computability.TuringMachine.Computable

namespace Xu.Complexity

abbrev Word := List Bool
abbrev Problem := Set Word

inductive PolyTime : (Word → Word) → Prop
  | machine {f : Word → Word} (m : Turing.TM2ComputableInPolyTime id id f)
      (finite : ∀ k, Finite (m.tm.Γ k)) : PolyTime f
  | comp {f g : Word → Word} : PolyTime g → PolyTime f → PolyTime (g ∘ f)

def P (L : Problem) :=
  ∃ f, PolyTime f ∧ ∀ x, x ∈ L ↔ f x = [true]

def NP (L : Problem) :=
  ∃ (q : Polynomial ℕ) (check : Problem), P check ∧
    ∀ x, x ∈ L ↔ ∃ y : Word, y.length = q.eval x.length ∧ x ++ y ∈ check

def Reduces (A B : Problem) :=
  ∃ f, PolyTime f ∧ ∀ x, x ∈ A ↔ f x ∈ B

def NPHard (L : Problem) := ∀ A, NP A → Reduces A L

def NPComplete (L : Problem) := NP L ∧ NPHard L

variable {A B C : Problem}

theorem p_subset_np (h : P A) : NP A := by
  refine ⟨0,A,h,fun x => ?_⟩
  simp

theorem Reduces.trans (h : Reduces A B) (k : Reduces B C) : Reduces A C := by
  obtain ⟨f,p,t⟩ := h
  obtain ⟨g,q,s⟩ := k
  exact ⟨g ∘ f,.comp q p,fun x => (t x).trans (s _)⟩

theorem Reduces.in_p (h : Reduces A B) (k : P B) : P A := by
  obtain ⟨f,p,t⟩ := h
  obtain ⟨g,q,s⟩ := k
  exact ⟨g ∘ f,.comp q p,fun x => (t x).trans (s _)⟩

theorem np_complete_iff (h : NPComplete B) :
    P B ↔ ∀ L, NP L ↔ P L := by
  exact ⟨fun b L => ⟨fun m => (h.2 L m).in_p b,p_subset_np⟩,
    fun z => (z B).mp h.1⟩

noncomputable def encodeGraph {n m : ℕ} (G : UGraph (Fin n) (Fin m)) : Word := by
  classical
  exact (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)

def hamiltonLanguage : Problem :=
  {x | ∃ (n m : ℕ) (G : UGraph (Fin n) (Fin m)), G.Simple ∧ encodeGraph G = x ∧ G.Hamiltonian}

def HamiltonNPComplete : Prop := NPComplete hamiltonLanguage

end Xu.Complexity
