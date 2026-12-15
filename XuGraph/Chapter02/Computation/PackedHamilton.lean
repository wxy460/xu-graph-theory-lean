import XuGraph.Chapter02.Computation.PortNumbers
import XuGraph.Chapter02.Computation.ClauseTour
import XuGraph.Chapter02.Computation.HamiltonCheck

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
namespace Lanes
open Xu.Decision


theorem encoded_ham {G : UGraph (Fin n) (Fin m)} (s : G.Simple) (h : n ≠ 2) :
    encodeGraph G ∈ hamiltonLanguage ↔ G.Hamiltonian := by
  refine ⟨?_,fun p => ⟨n,m,G,s,rfl,p⟩⟩
  rintro ⟨k,d,H,_,e,p⟩
  have t := congrArg (fun w : Word => root w.length) e
  simp only [graph_length,root_square] at t
  subst k
  have u : H.Adj = G.Adj := by
    funext x y
    apply propext
    rw [← graph_cell,← graph_cell G,e]
  rw [undirected H (by simpa [UGraph.order] using h),u] at p
  exact (undirected G (by simpa [UGraph.order] using h)).mpr p

theorem port_grid (N : ℕ) (l : 0 < N) (R : ℕ → ℕ → Prop) :
    grid (N*4) (N*4) (edgeAt R) ∈ hamiltonLanguage ↔
      Tour (fun x y : Fin N => R x.val y.val) := by
  letI : NeZero N := ⟨l.ne'⟩
  let H : SimpleGraph (Fin (N*4)) :=
    ⟨fun x y => edgeAt R x.val y.val,fun _ _ h => h.symm,⟨fun i => edge_loop _ _⟩⟩
  obtain ⟨d,G,s,p⟩ := simple_exists H
  have t : G.Adj = fun x y => edgeAt R x.val y.val := funext fun x => funext fun y => propext (p x y)
  rw [← encode_eq_grid (R := edgeAt R) p,encoded_ham s (by omega),
    undirected G (by unfold UGraph.order;rw [Fintype.card_fin];omega),t,port_tour]

def satGraph (n m : ℕ) (L : LiteralTable) : Word :=
  grid (total n m * 4) (total n m * 4) (edgeAt (arcAt n m L))

theorem satGraph_iff (n m : ℕ) (L : LiteralTable) :
    satGraph n m L ∈ hamiltonLanguage ↔ ∃ w, Satisfied n m L w := by
  rw [satGraph,port_grid _ (by unfold total;omega)]
  exact (matrix_tour n m L).trans (clause_tour n m L)

theorem empty_no_graph : [] ∉ hamiltonLanguage := by
  rintro ⟨n,m,G,_,e,_⟩
  obtain ⟨x⟩ := G.vertices
  have t := congrArg List.length e
  have l : 0 < n*n := Nat.mul_pos (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt x.isLt)
  rw [graph_length,List.length_nil] at t
  exact l.ne' t

end Lanes

end

end Xu.Complexity.Stack
