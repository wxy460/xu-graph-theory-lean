import XuGraph.Chapter07.GrayLiftFibers
import XuGraph.Chapter07.GrayLiftEdgeCount
import XuGraph.Chapter07.GrayLiftGraph

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


theorem listing (s : G.Simple) : Nonempty (Listing G.Adj E) := by
  choose f hf using fun e => Sym2.mk_surjective (G.ends e)
  have pair (e : E) : s((f e).1,(f e).2) = G.ends e := hf e
  refine ⟨f,fun e => ⟨e,(pair e).symm⟩,?_,?_,?_⟩
  · intro e d k
    apply s.2
    rw [← pair,← pair,k]
  · intro e d k
    have j : e = d := by
      apply s.2
      rw [← pair,← pair,← k]
      exact Sym2.eq_swap
    subst d
    apply s.1 e
    rw [UGraph.Loop,← pair,Sym2.mk_isDiag_iff]
    exact congrArg Prod.snd k
  rintro x y ⟨e,h⟩
  obtain l|l := Sym2.eq_iff.mp ((pair e).trans h)
  · exact ⟨e,Or.inl (Prod.ext l.1 l.2)⟩
  exact ⟨e,Or.inr (Prod.ext l.1 l.2)⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
theorem order_of_cover [NeZero p] (s : G.Simple) (h : G.Connected) (k : G.order ≤ G.size + 1)
    (o : V) : Nat.card (Vertex G.Adj o p) = G.order * p ^ (G.size + 1 - G.order) := by
  obtain ⟨L⟩ := listing s
  haveI := G.vertices
  have j : 0 < G.order := Fintype.card_pos
  obtain ⟨a,b⟩ := order (p := p) (fun _ _ => G.adj_symm) h o
  rw [L.count,Nat.card_eq_fintype_card (α := E),Nat.card_eq_fintype_card (α := V)] at b
  rw [a,Nat.card_eq_fintype_card (α := V)]
  apply congrArg (G.order * ·)
  apply Nat.mul_right_cancel (Nat.pow_pos (NeZero.pos p) (n := G.order - 1))
  rw [← pow_add,show G.size + 1 - G.order + (G.order - 1) = G.size by omega]
  exact b.symm

def Attains (n : ℕ) :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (G : UGraph V E),
    G.order = n ∧ G.Simple ∧ G.Connected ∧ G.Regular 3 ∧ G.Semisymmetric

theorem cover [Fact p.Prime] (big : 3 < p) (pc : ¬p ∣ G.order)
    (s : G.Simple) (h : G.Connected) (r : G.Regular 3) (t : G.Semisymmetric) :
    Attains (G.order * p ^ (G.size + 1 - G.order)) := by
  obtain ⟨o⟩ := G.vertices
  have a : Linked G.Adj := ⟨of_semisymmetric s r t,h⟩
  have k := inherits a big (by rwa [Nat.card_eq_fintype_card]) o
  haveI : Nonempty (Vertex G.Adj o p) := ⟨root _ _ _⟩
  have j := G.regular_count r
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,diagramOf k,
    (Nat.card_eq_fintype_card (α := Vertex G.Adj o p)).symm.trans
      (order_of_cover s h (by omega) o),realizes k⟩

theorem gray [hp : Fact p.Prime] (big : 3 < p) : Attains (54 * p ^ 28) := by
  obtain ⟨a,s,h,r,t⟩ := Gray.figure712_right
  have pc : ¬p ∣ Gray.graph.order := by
    rw [a,show 54 = 2*3^3 by decide]
    intro e
    rcases hp.out.dvd_mul.mp e with i|i
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) i
    exact Nat.not_dvd_of_pos_of_lt (by decide) big (hp.out.dvd_of_dvd_pow i)
  have c := cover big pc s h r t
  have z : Gray.graph.size = 81 := by
    have b := Gray.graph.regular_count r
    omega
  rw [a,z] at c
  exact c

theorem unbounded (m : ℕ) : ∃ n > m, Attains n := by
  obtain ⟨p,l,pr⟩ := Nat.exists_infinite_primes (m + 4)
  haveI : Fact p.Prime := ⟨pr⟩
  have z : p ≤ p ^ 28 := Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,gray (p := p) (by omega)⟩

end Lift

end Flags.Cubic

end
end Xu
