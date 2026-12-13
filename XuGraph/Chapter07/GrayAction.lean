import XuGraph.Chapter07.FlagSeeds

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

namespace Gray

abbrev Point := Fin 3 → Fin 3
abbrev Line := Fin 3 × Fin 3 × Fin 3

def line (v : Point) (k : Fin 3) : Line := (k,v (k+1),v (k+2))

def onLine (v : Point) (l : Line) := v (l.1+1) = l.2.1 ∧ v (l.1+2) = l.2.2

instance : DecidableRel onLine := fun _ _ => by unfold onLine;infer_instance

def graph := diagram onLine

theorem line_iff (v : Point) (l : Line) : onLine v l ↔ line v l.1 = l := by
  rcases l with ⟨a,b,c⟩;simp [onLine,line]

def rotate (s : Fin 3) (u : Point) : Equiv.Perm Point :=
  ((Equiv.addRight s).arrowCongr (Equiv.refl _)).trans (Equiv.addRight u)

def shift (s : Fin 3) (u : Point) : Equiv.Perm Line :=
  (Equiv.prodCongr (Equiv.addRight s) (Equiv.refl _)).trans
    (Equiv.prodCongrRight fun i => Equiv.prodCongr (Equiv.addRight (u (i+1)))
      (Equiv.addRight (u (i+2))))

theorem point_image (s : Fin 3) (u v : Point) (i : Fin 3) :
    rotate s u v (i+s) = v i + u (i+s) := by
  change v ((Equiv.addRight s).symm ((Equiv.addRight s) i)) + u (i+s) = _
  rw [Equiv.symm_apply_apply]

theorem line_image (s : Fin 3) (u v : Point) (k : Fin 3) :
    shift s u (line v k) = line (rotate s u v) (k+s) := by
  change (k+s,v (k+1)+u (k+s+1),v (k+2)+u (k+s+2)) = _
  unfold line
  rw [add_right_comm k s 1,add_right_comm k s 2,point_image,point_image]

theorem action (s : Fin 3) (u : Point) : Iso onLine (rotate s u) (shift s u) := by
  intro v l
  rw [line_iff,line_iff,← (shift s u).injective.eq_iff,line_image]
  rfl

theorem transitive : Transitive onLine := by
  intro x a y b h g
  let s := b.1 - a.1
  let u := y - ((Equiv.addRight s).arrowCongr (Equiv.refl (Fin 3))) x
  have f : rotate s u x = y := by
    change ((Equiv.addRight s).arrowCongr (Equiv.refl (Fin 3))) x + u = y
    exact add_sub_cancel _ _
  refine ⟨rotate s u,shift s u,action s u,f,?_⟩
  calc
    _ = shift s u (line x a.1) := by rw [(line_iff _ _).mp h]
    _ = line y (a.1+s) := by rw [line_image,f]
    _ = b := by rw [show a.1+s = b.1 from add_sub_cancel _ _,← line_iff];exact g

theorem regular3 : graph.Regular 3 := by
  apply regular (R := onLine) <;> decide +kernel

theorem order54 : graph.order = 54 := by
  simp [UGraph.order,Point,Line]

end Gray

end Flags

end
end Xu
