import XuGraph.Chapter06.ThreeExtend

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
variable {L M : Multiset (Sym2 V)} {D H : Multiset (V × V)}

abbrev project : R →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) _

def inject : ZMod 3 →+ R where
  toFun x := 4 * (x.val : R)
  map_zero' := by decide
  map_add' := by decide

theorem injection (r : ZMod 3) : project (inject r) = r := by revert r;decide

def phase (n : ℕ) : R := 3 * n

theorem phase_add (m n : ℕ) : phase (m+n) = phase m + phase n := by
  simp [phase,mul_add]

theorem phase_mod (n : ℕ) : phase n = if n % 2 = 0 then 0 else 3 := by
  have a := Nat.mod_add_div n 2
  have b : phase (2 * (n/2)) = 0 := by
    rw [phase,Nat.cast_mul,← mul_assoc,show (3 : R) * (↑(2 : ℕ) : R) = 0 by decide,zero_mul]
  have e : phase n = phase (n%2) := by
    conv => lhs;rw [← a,phase_add,b,add_zero]
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> decide

theorem phase_gap (n : ℕ) (r : ZMod 3) : n%2 = gap (phase n + inject r) %2 := by
  rw [phase_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> revert r <;> decide

theorem phase_project (n : ℕ) : project (phase n) = 0 := by
  rw [phase_mod];split <;> decide

theorem phase_edge (x y : V) (A : Finset V) :
    phase (crosses A s(x,y)) = (if x ∈ A then (3 : R) else 0) + (if y ∈ A then 3 else 0) := by
  rw [crosses_mk]
  by_cases m : x ∈ A <;> by_cases n : y ∈ A <;> simp only [m,n,iff_self,true_iff,iff_true,if_true,if_false] <;> decide

theorem phase_cut (L : Multiset (Sym2 V)) (A : Finset V) :
    (∑ x ∈ A, phase (width L {x})) = phase (width L A) := by
  induction L using Multiset.induction_on with
  | empty => simp [phase]
  | cons e L ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [width_cons,phase_add,sum_add_distrib,ih,phase_edge,mem_singleton]
      simp

def request (L : Multiset (Sym2 V)) (S : Finset V) (b : V → ZMod 3) : Task V :=
  ⟨S,L,fun _ => 0,fun _ => 0,fun x => phase (width L {x}) + inject (b x)⟩

theorem request_goal (L : Multiset (Sym2 V)) (S : Finset V) (b : V → ZMod 3) (A : Finset V) :
    (request L S b).goal A = phase (width L A) + inject (∑ x ∈ A, b x) := by
  simp only [request,Task.goal,sum_add_distrib,phase_cut,map_sum]

theorem prescribed (h : Within L S) (b : V → ZMod 3) (m : ∑ x ∈ S, b x = 0)
    (t : ∀ A, Piece S A → 4 + gap (phase (width L A) + inject (∑ x ∈ A, b x)) ≤ width L A) :
    ∃ D, forget D = L ∧ ∀ x ∈ S, project (net D {x}) = b x := by
  have g : (request L S b).Valid := by
    apply Task.plain h
    · change (request L S b).goal S = _
      rw [request_goal,h.full,m]
      simp [phase,Task.off,request]
    · simp [Task.total,request]
    · intro A _
      rw [request_goal]
      simpa [Task.degree,request,Task.total] using phase_gap (width L A) (∑ x ∈ A, b x)
    intro A j
    rw [Task.Adequate,request_goal]
    simpa [request,Task.degree,Task.total] using t A j
  obtain ⟨D,f,i⟩ := g.orient
  refine ⟨D,f,fun x k => ?_⟩
  have e : net D {x} = phase (width L {x}) + inject (b x) := by
    simpa [request] using i x k
  rw [e,map_add,injection,phase_project,zero_add]

end ModThree

end
end Xu
