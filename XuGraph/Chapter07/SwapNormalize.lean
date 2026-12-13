import XuGraph.Chapter07.SwapJoint
import XuGraph.Chapter07.SwapSign

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

structure Alignment (S T : Finset (Perm V)) where
  src : Only S
  dst : Only T
  e : Perm V ≃ Perm V
  unit : e 1 = 1
  link : ∀ p q, p⁻¹ * q ∈ S ↔ (e p)⁻¹ * e q ∈ T

theorem normalize (a : Only S) (b : Only T) (t : (network a).Isomorphic (network b)) :
    Nonempty (Alignment S T) := by
  obtain ⟨p,h⟩ := (UGraph.iso_iff (G := network a) (H := network b)
    (UGraph.asGraph_simple _).2 (UGraph.asGraph_simple _).2).mp t
  refine ⟨a,b,p.trans (Equiv.mulLeft (p 1)⁻¹),by simp,fun x y => ?_⟩
  have k := h x y
  rw [adjacent,adjacent] at k
  simpa [mul_assoc] using k

namespace Alignment
variable (f : Alignment S T) {r : Perm V}

theorem steps (p : Perm V) : p ∈ S ↔ f.e p ∈ T := by
  simpa [f.unit] using f.link 1 p

theorem after_swap (i : g ∈ S) (w : Perm V) : g*w ∈ S ↔ f.e g * f.e w ∈ T := by
  simpa only [f.src.inv i,f.dst.inv ((f.steps _).mp i)] using f.link g w

theorem extra (i : g ∈ S) (j : h ∈ S) (w : Perm V) :
    Extra S g h w ↔ Extra T (f.e g) (f.e h) (f.e w) := by
  have u : w ≠ 1 ↔ f.e w ≠ 1 := by
    have t : f.e w ≠ f.e 1 ↔ w ≠ 1 := f.e.injective.ne_iff
    rwa [f.unit,iff_comm] at t
  exact and_congr u (and_congr (f.after_swap i w) (f.after_swap j w))

theorem touch (i : g ∈ S) (j : h ∈ S) (p : g ≠ h) :
    Touch g h ↔ Touch (f.e g) (f.e h) := by
  unfold Touch
  rw [intersection_iff f.src i j p,
    intersection_iff f.dst ((f.steps _).mp i) ((f.steps _).mp j) (f.e.injective.ne p)]
  exact not_congr (f.e.existsUnique_congr (f.extra i j))

theorem joint (i : g ∈ S) (j : h ∈ S) (k : r ∈ S) (p : g ≠ h) :
    Joint g h r ↔ Joint (f.e g) (f.e h) (f.e r) := by
  by_cases q : g = r
  · subst r
    simpa [Joint,Touch,and_left_comm,and_comm,and_assoc] using f.touch i j p
  by_cases l : h = r
  · subst r
    simpa [Joint,Touch] using f.touch i j p
  rw [joint_iff f.src i j k p q l,
    joint_iff f.dst ((f.steps _).mp i) ((f.steps _).mp j) ((f.steps _).mp k)
      (f.e.injective.ne p) (f.e.injective.ne q) (f.e.injective.ne l),
    f.touch i j p,f.touch i k q,f.touch j k l]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    not_congr (f.e.exists_congr fun w => and_congr (f.extra i j w) (f.after_swap k w))

end Alignment

end Swaps

end Cayley

end
end Xu
