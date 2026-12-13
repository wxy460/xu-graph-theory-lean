import XuGraph.Chapter07.CayleyMinimal
import XuGraph.Chapter02.Trees
import XuGraph.Chapter01.EulerExamples

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

def Only (S : Finset (Perm V)) := ∀ g ∈ S, g.IsSwap

theorem Only.sub (a : Only S) (b : T ⊆ S) : Only T := fun q i => a q (b i)

theorem Only.excludes (a : Only S) : 1 ∉ S := by
  intro h
  obtain ⟨x,y,d,e⟩ := a _ h
  have u := DFunLike.congr_fun e x
  exact d (by simpa using u)

theorem Only.inv (a : Only S) (i : g ∈ S) : g⁻¹ = g := by
  obtain ⟨x,y,_,rfl⟩ := a _ i
  exact swap_inv _ _

theorem Only.closed (a : Only S) : invSet S = S := by
  ext q
  rw [mem_invSet]
  constructor
  · intro i
    rwa [← inv_inv q,a.inv i]
  exact fun i => (a.inv i).symm ▸ i

def base (S : Finset (Perm V)) : SimpleGraph V where
  Adj i j := i ≠ j ∧ swap i j ∈ S
  symm := by
    intro i j h
    exact ⟨h.1.symm,(swap_comm i j) ▸ h.2⟩
  loopless := ⟨fun _ i => i.1 rfl⟩

def network (a : Only S) := undirected S a.excludes a.closed

theorem adjacent (a : Only S) (p q : Perm V) :
    (network a).Adj p q ↔ p⁻¹ * q ∈ S := adj a.excludes a.closed p q

theorem conjugate (d : x ≠ y) (e : x ≠ z) :
    swap x z = swap y z * swap x y * swap y z := by
  rw [swap_mul_swap_mul_swap d e,swap_comm]

theorem factor [Finite V] (p : Perm V) : ∃ L : List (Perm V),
    L.prod = p ∧ ∀ q ∈ L, q.IsSwap := by
  letI := Fintype.ofFinite V
  exact ⟨_,(truncSwapFactors p).out.property⟩

theorem on_walk (p : (base S).Reachable x y) :
    swap x y ∈ Subgroup.closure (S : Set (Perm V)) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at p
  induction p with
  | refl => rw [swap_self];exact Subgroup.one_mem _
  | @tail u v _ q ih =>
    have h : swap u v ∈ Subgroup.closure (S : Set (Perm V)) := Subgroup.subset_closure q.2
    by_cases b : x = v
    · rw [b,swap_self];exact Subgroup.one_mem _
    by_cases d : x = u
    · rwa [d]
    rw [conjugate d b]
    exact mul_mem (mul_mem h ih) h

theorem stays (a : Only S) (p : g ∈ Subgroup.closure (S : Set (Perm V))) :
    ∀ x, (base S).Reachable x (g x) := by
  induction p using Subgroup.closure_induction with
  | mem f i =>
    obtain ⟨x,y,d,rfl⟩ := a f i
    intro w
    have t : (base S).Adj x y := ⟨d,i⟩
    by_cases j : w = x
    · rw [j,swap_apply_left];exact t.reachable
    by_cases k : w = y
    · rw [k,swap_apply_right];exact t.symm.reachable
    rw [swap_apply_of_ne_of_ne j k]
  | one => intro w; exact SimpleGraph.Reachable.rfl
  | mul f q _ _ i j => exact fun w => (j w).trans (i (q w))
  | inv f _ i => exact fun w => by simpa using (i (f⁻¹ w)).symm

theorem generate [Finite V] [Nonempty V] (a : Only S) :
    Generates S ↔ (base S).Connected := by
  constructor
  · intro h
    refine ⟨fun i j => ?_⟩
    have t : swap i j ∈ Subgroup.closure (S : Set (Perm V)) := by rw [h];trivial
    simpa using stays a t i
  intro c
  unfold Generates
  apply top_unique
  rw [← closure_isSwap]
  apply (Subgroup.closure_le _).mpr
  rintro q ⟨i,j,_,rfl⟩
  exact on_walk (c i j)

theorem connected [Finite V] [Nonempty V] (a : Only S) :
    (network a).Connected ↔ (base S).Connected := by
  rw [← generate a,← strong_iff]
  have r : (network a).Adj = (digraph S).Arc :=
    funext fun _ => funext fun _ => propext (UGraph.asGraph_adj _ _ _)
  unfold UGraph.Connected DGraph.Strong DGraph.Reaches
  rw [r]

end Swaps

end Cayley

end
end Xu
