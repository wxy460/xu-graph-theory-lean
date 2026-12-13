import XuGraph.Chapter06.RoundPairs
import XuGraph.Chapter06.RegularCut
import XuGraph.Chapter01.Parts
import XuGraph.Chapter01.Tournaments

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open RoundRobin

namespace PartColor
variable [Fintype V] {s : G.Simple} {p : V → Fin k} {n : ℕ}

theorem number (a : EqualParts (G.toSimpleGraph s) p n) : G.order = k*n := by
  simpa [order,a.2] using (part_sum p).symm

theorem positive (a : EqualParts (G.toSimpleGraph s) p n) : 0 < k ∧ 0 < n := by
  have t : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  rw [number a] at t
  exact ⟨Nat.pos_of_ne_zero (by intro e; simp [e] at t), Nat.pos_of_ne_zero (by intro e; simp [e] at t)⟩

theorem codes (a : EqualParts (G.toSimpleGraph s) p n) (A : Type*) [Fintype A]
    (c : Fintype.card A = n) : ∃ q : V → A, ∀ x y, p x = p y → q x = q y → x = y := by
  let f (i : Fin k) : {v // p v = i} ≃ A := Fintype.equivOfCardEq
    (by rw [c,← a.2 i];simp [partSize,Fintype.card_subtype])
  refine ⟨fun x => f (p x) ⟨x,rfl⟩,?_⟩
  intro x y e g
  suffices h : f (p y) ⟨x,e⟩ = f (p y) ⟨y,rfl⟩ from congrArg Subtype.val ((f _).injective h)
  have use (i : Fin k) (j : p x = i) : f i ⟨x,j⟩ = f (p x) ⟨x,rfl⟩ := by
    subst i
    rfl
  exact (use _ e).trans g

theorem even_k (a : EqualParts (G.toSimpleGraph s) p n) (z : Even k) :
    G.EdgeColorable ((k-1)*n) := by
  have b := positive a
  obtain ⟨t,l⟩ := z
  let u : Fin k ≃ Option (Slot (t-1)) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_option,ZMod.card]; omega)
  letI : NeZero n := ⟨b.2.ne'⟩
  obtain ⟨q,h⟩ := codes a (ZMod n) (ZMod.card n)
  have r := RoundPairs.color s (u ∘ p) q
    (fun x y e => h x y (u.injective e)) (fun x y d => u.injective.ne ((a.1.2 x y).mp d))
    Finset.univ (fun _ _ _ => Finset.mem_univ _)
  rwa [Finset.card_univ,ZMod.card,show 2*(t-1)+1=k-1 by omega] at r

theorem even_n (a : EqualParts (G.toSimpleGraph s) p n) (z : Even n) :
    G.EdgeColorable ((k-1)*n) := by
  have b := positive a
  obtain ⟨t,l⟩ := z
  letI : NeZero t := ⟨by omega⟩
  obtain _|k := k
  · omega
  obtain ⟨q,h⟩ := codes a (Bool × ZMod t) (by rw [Fintype.card_prod,Fintype.card_bool,ZMod.card];omega)
  let v (x : V) := RoundPairs.seat (p x) (q x).1
  let S := (Finset.univ : Finset (Slot k)).erase 0
  have r := RoundPairs.color s v (fun x => (q x).2)
    (fun x y e g => h x y (RoundPairs.separate e).1 (Prod.ext (RoundPairs.separate e).2 g))
    (fun x y d e => ((a.1.2 x y).mp d) (RoundPairs.separate e).1)
    S (fun x y d => Finset.mem_erase.mpr ⟨RoundPairs.skip_zero ((a.1.2 x y).mp d) _ _,Finset.mem_univ _⟩)
  have u : S.card = 2*k := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
    omega
  rwa [u,show 2*k*t=(k+1-1)*n by rw [l,Nat.add_sub_cancel];ring] at r

variable [DecidableEq V] [Fintype E]

theorem regular (a : EqualParts (G.toSimpleGraph s) p n) : G.Regular ((k-1)*n) := by
  intro x
  have u : (G.toSimpleGraph s).neighborFinset x =
      Finset.univ \ Finset.univ.filter (fun y => p y = p x) := by
    ext y
    simp [a.1.2,ne_comm]
  rw [G.simple_degree s,← SimpleGraph.card_neighborFinset_eq_degree,u,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  change G.order - partSize p (p x) = _
  rw [number a,a.2,Nat.sub_mul,one_mul]

theorem classify (a : EqualParts (G.toSimpleGraph s) p n) (hk : 2 ≤ k) :
    (Even (n*k) → G.ClassOne) ∧ (Odd (n*k) → G.ClassTwo) := by
  have r := regular a
  have b := positive a
  constructor
  · intro e
    refine ⟨s,le_antisymm ?_ (vizing s).1⟩
    rw [G.regular_max r,chiEdge_le]
    rcases Nat.even_mul.mp e with l|l
    · exact even_n a l
    exact even_k a l
  exact fun o => r.odd_second s (Nat.mul_pos (by omega) b.2) (by rwa [number a,mul_comm])

end PartColor

end Xu.UGraph
