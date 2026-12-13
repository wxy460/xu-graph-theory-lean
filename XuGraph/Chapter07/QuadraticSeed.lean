import XuGraph.Chapter07.QuadraticFlags

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

namespace Quadratic
variable {p : ℕ} [Fact p.Prime]

theorem three (h : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp (by
    intro t; have := Nat.le_of_dvd (by decide) t; omega))

theorem four (h : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  simpa using (mt (ZMod.natCast_eq_zero_iff 4 p).mp (by
    intro t; have := Nat.le_of_dvd (by decide) t; omega))

theorem scale (h : 5 ≤ p) (x y z : ZMod p) (i : Bool) (e : y-z = 4*(x-z)) :
    block x (z,i) ↔ block y (z,i) := by
  have f := (quadraticChar_one_iff_isSquare (four h)).mpr
    (show IsSquare (4 : ZMod p) from ⟨2,by norm_num⟩)
  simp only [block,e,map_mul,f,one_mul]

theorem close (h : 5 ≤ p) : Close (block (p := p)) := by
  intro x y
  have a : Near block x x := by
    exact ⟨(x-1,true),by simp [block,sign],by simp [block,sign]⟩
  refine ⟨x,a,?_⟩
  by_cases e : x = y
  · exact e ▸ a
  let z := (4*x-y)/3
  have q : y-z = 4*(x-z) := by
    have l : z*3 = 4*x-y := div_mul_cancel₀ _ (three h)
    linear_combination l
  have u : x - z ≠ 0 := by
    intro l
    rw [l,mul_zero] at q
    exact e ((sub_eq_zero.mp l).trans (sub_eq_zero.mp q).symm)
  obtain ⟨i,t⟩ : ∃ i, block x (z,i) := by
    rcases quadraticChar_dichotomy u with r|r
    · exact ⟨true,r⟩
    exact ⟨false,r⟩
  exact ⟨(z,i),t,(scale h x y z i q).mp t⟩

theorem distinct (h : 5 ≤ p) : Distinct (block (p := p)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ g
  let t := 3*(x-y)
  have shift (v : ZMod p) : block v (x,i) → block (v+t) (x,i) := by
    let u := (v+3*x)/4
    have e : u*4 = v+3*x := div_mul_cancel₀ _ (four h)
    have l : v-x = 4*(u-x) := by linear_combination -e
    have r : v+t-y = 4*(u-y) := by unfold t;linear_combination -e
    exact fun a => (g _).mpr ((scale h _ _ _ _ r).mp ((g _).mp ((scale h _ _ _ _ l).mpr a)))
  obtain ⟨b,a⟩ := hit h (x,i)
  have all (m : ℕ) : block (b + (m : ZMod p)*t) (x,i) := by
    induction m with
    | zero => simpa
    | succ m ih => simpa [add_mul,add_assoc] using shift _ ih
  have e : x = y := by
    by_contra f
    have u := mul_ne_zero (three h) (sub_ne_zero.mpr f)
    have l := all ((x-b)/t).val
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ u,add_sub_cancel] at l
    exact avoids _ _ l
  subst y
  exact Prod.ext rfl (sig_inj (a.symm.trans ((g b).mp a)))

theorem seed (h : 5 ≤ p) : Seed (block (p := p)) p (p-1) :=
  ⟨ZMod.card _,by simp [ZMod.card,mul_comm],transitive,distinct h,close h,hit h,degree⟩

end Quadratic

end Flags

end
end Xu
