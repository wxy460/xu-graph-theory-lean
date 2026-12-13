import XuGraph.Chapter03.PlatoClassification

namespace Xu.Space
open Module
noncomputable section

abbrev Vec := ℝ × ℝ × ℝ

def dot (x y : Vec) : ℝ := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

theorem comm (x y : Vec) : dot x y = dot y x := by unfold dot;ring
@[simp] theorem addL (x y z : Vec) : dot (x+y) z = dot x z + dot y z := by simp [dot];ring
@[simp] theorem addR (x y z : Vec) : dot x (y+z) = dot x y + dot x z := by simp [dot];ring
@[simp] theorem subL (x y z : Vec) : dot (x-y) z = dot x z - dot y z := by simp [dot];ring
@[simp] theorem subR (x y z : Vec) : dot x (y-z) = dot x y - dot x z := by simp [dot];ring
@[simp] theorem scaleL (r : ℝ) (x y : Vec) : dot (r • x) y = r * dot x y := by simp [dot];ring
@[simp] theorem scaleR (r : ℝ) (x y : Vec) : dot x (r • y) = r * dot x y := by simp [dot];ring
@[simp] theorem zeroL (x : Vec) : dot 0 x = 0 := by simp [dot]
@[simp] theorem zeroR (x : Vec) : dot x 0 = 0 := by simp [dot]

theorem definite {x : Vec} (d : dot x x = 0) : x = 0 := by
  unfold dot at d
  ext <;> simp <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]

theorem normal_basis {a b d : Vec} (h : dot a a * dot b b ≠ 1) (k : dot a b = 1)
    (u : dot d a = 0) (v : dot d b = 0) (m : d ≠ 0) :
    LinearIndependent ℝ ![a,b,d] := by
  rw [Fintype.linearIndependent_iff]
  intro g t
  have p := congrArg (fun x => dot x a) t
  have q := congrArg (fun x => dot x b) t
  have r := congrArg (fun x => dot x d) t
  simp [Fin.sum_univ_succ,k,u,v,comm b a,comm a d,comm b d] at p q r
  have z : g 0 = 0 := (mul_eq_zero.mp
    (show g 0 * (dot a a * dot b b - 1) = 0 by linear_combination dot b b * p - q)).resolve_right
      (sub_ne_zero.mpr h)
  rw [z,zero_mul,zero_add] at p
  intro i
  fin_cases i
  · exact z
  · exact p
  exact r.resolve_right (fun l => m (definite l))

theorem perpendicular {a b d x : Vec} (li : LinearIndependent ℝ ![a,b,d])
    (i : dot x a = 0) (j : dot x b = 0) (l : dot x d = 0) : x = 0 := by
  have t := li.span_eq_top_of_card_eq_finrank (by simp [Vec,finrank_prod,finrank_self])
  have m : x ∈ Submodule.span ℝ (Set.range ![a,b,d]) := by rw [t];trivial
  apply definite
  exact Submodule.span_induction (p := fun y _ => dot x y = 0)
    (by rintro _ ⟨w,rfl⟩;fin_cases w <;> assumption) (zeroR _)
    (fun _ _ _ _ p q => by simp only [addR,p,q,add_zero]) (fun _ _ _ p => by simp only [scaleR,p,mul_zero]) m

theorem reflect {a b y z : Vec} (h : dot a a * dot b b ≠ 1) (k : dot a b = 1)
    (ya : dot y a = 1) (yb : dot y b = 1) (za : dot z a = 1) (zb : dot z b = 1)
    (t : dot y y = dot z z) (m : z ≠ y) (c d : ℝ)
    (p : c * dot a a + d = 1) (q : c + d * dot b b = 1) :
    z = (2*c) • a + (2*d) • b - y := by
  have n := normal_basis (d := z-y) h k (by rw [subL,za,ya,sub_self])
    (by rw [subL,zb,yb,sub_self]) (sub_ne_zero.mpr m)
  apply sub_eq_zero.mp
  apply perpendicular n
  · simp only [subL,addL,scaleL,comm b a,k,ya,za];linarith
  · simp only [subL,addL,scaleL,k,yb,zb];linarith
  simp only [subR,subL,addL,scaleL,comm b z,comm a z,comm b y,comm a y,comm z y,ya,za,yb,zb,t]
  ring

end
end Xu.Space
