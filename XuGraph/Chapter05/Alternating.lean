import XuGraph.Chapter05.MatchedPoints
import XuGraph.Chapter01.CycleSets
import XuGraph.Chapter01.PathSplit
import Mathlib.Data.Set.SymmDiff

namespace Xu
open Set
open scoped symmDiff
variable {V E : Type*} {G : UGraph V E} {M N A B : Set E} {x y z : V} {e : E}
  {a b c : Bool} {l m : List E}

namespace Alternation

def Run (M N : Set E) : Bool → Bool → List E → Prop
  | a,b,[] => a = b
  | a,b,e::l => (if a then e ∈ M else e ∈ N) ∧ Run M N (!a) b l

theorem Run.append (r : Run M N a b l) (s : Run M N b c m) : Run M N a c (l ++ m) := by
  induction l generalizing a with
  | nil => rw [Run] at r; exact r.symm ▸ s
  | cons _ _ ih => exact ⟨r.1,ih r.2⟩

theorem Run.reverse (r : Run M N a b l) : Run M N (!b) (!a) l.reverse := by
  induction l generalizing a with
  | nil => rw [Run] at r; rw [List.reverse_nil,Run,r]
  | cons e _ ih =>
    rw [List.reverse_cons]
    exact (ih r.2).append (by rw [Bool.not_not];exact ⟨r.1,rfl⟩)

theorem Run.mono (r : Run M N a b l) (h : M ⊆ A) (k : N ⊆ B) :
    Run A B a b l := by
  induction l generalizing a with
  | nil => exact r
  | cons e _ ih =>
    refine ⟨?_,ih r.2⟩
    cases a
    · exact k r.1
    exact h r.1

theorem Run.parity (r : Run M N a b l) : Even l.length ↔ a = b := by
  induction l generalizing a with
  | nil => rw [Run] at r;simp [r]
  | cons e t ih =>
    have z := ih r.2
    cases a <;> cases b <;> simp [Nat.even_iff] at z ⊢ <;> omega

theorem Run.first {p : G.Walk x y} (r : Run M N true b p.edges)
    (n : x ≠ y) : G.Saturated M x := by
  cases p with
  | nil => exact (n rfl).elim
  | cons i t _ => exact ⟨i,r.1,by rw [UGraph.Inc,t];exact Sym2.mem_mk_left _ _⟩

theorem Run.last {p : G.Walk x y} (r : Run M N a false p.edges)
    (n : x ≠ y) : G.Saturated M y := by
  have s : ∀ ⦃e u v⦄, G.step e u v → G.step e v u :=
    fun _ _ _ h => h.trans (Sym2.eq_swap)
  apply Run.first (p := p.reverse s) (N := N) (b := !a) _ n.symm
  rw [Chain.reverse_edges]
  exact r.reverse

end Alternation

namespace Chain

def edgeSupport {R : E → V → V → Prop} (p : Chain R x y) : Set E := {e | e ∈ p.edges}

theorem mem_edgeSupport {R : E → V → V → Prop} {p : Chain R x y} :
    e ∈ p.edgeSupport ↔ e ∈ p.edges := Iff.rfl

end Chain

namespace UGraph
open Alternation
variable {p : G.Walk x y}

def Alternating (G : UGraph V E) (M N : Set E) {x y : V} (p : G.Walk x y) :=
  p.Path ∧ ∃ a b, Run M N a b p.edges

def BookAlternating (G : UGraph V E) (M N : Set E) {x y : V} (p : G.Walk x y) :=
  M.Nonempty ∧ N.Nonempty ∧ Disjoint M N ∧ G.Alternating M N p

def Augmenting (G : UGraph V E) (M : Set E) {x y : V} (p : G.Walk x y) :=
  G.Alternating M Mᶜ p ∧ x ≠ y ∧ G.Unsaturated M x ∧ G.Unsaturated M y

def HasAugmentation (G : UGraph V E) (M : Set E) :=
  ∃ x y, ∃ p : G.Walk x y, G.Augmenting M p

theorem Augmenting.run (h : G.Augmenting M p) :
    Run M Mᶜ false true p.edges := by
  obtain ⟨_,a,b,r⟩ := h.1
  cases a
  · cases b
    · exact (h.2.2.2 (r.last h.2.1)).elim
    exact r
  exact (h.2.2.1 (r.first h.2.1)).elim

theorem Augmenting.odd (h : G.Augmenting M p) : Odd p.length :=
  Nat.not_even_iff_odd.mp (fun e => Bool.false_ne_true (h.run.parity.mp e))

theorem Augmenting.book (h : G.Augmenting M p) (m : M.Nonempty) :
    G.BookAlternating M Mᶜ p := by
  have a := h.run
  refine ⟨m,?_,disjoint_compl_right,h.1⟩
  have b : p.edges ≠ [] := by intro e;rw [e,Run] at a;contradiction
  cases e : p.edges with
  | nil => exact (b e).elim
  | cons g t => rw [e] at a;exact ⟨g,a.1⟩

def switched (M : Set E) (p : G.Walk x y) := M ∆ p.edgeSupport

end UGraph
end Xu
