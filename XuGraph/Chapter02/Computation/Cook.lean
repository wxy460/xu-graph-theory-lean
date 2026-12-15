import XuGraph.Chapter02.Computation.Trace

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
open Turing
variable {M : FinTM2}

theorem machine_formula {R : A → Word → Prop} (d : Describes Γ R)
    {h : Word → Word} (a : TM2ComputableInPolyTime id id h) (f : ∀ k, Finite (a.tm.Γ k)) :
    Describes Γ (Image R h) := by
  letI : ∀ k, Fintype (a.tm.Γ k) := fun k => Fintype.ofFinite _
  obtain ⟨F,s,l,c,o,m,u,v⟩ := d
  refine ⟨_,fun x w => resultAt a (l x) w,_,c.past.and (legal_clauses a m o),see_result a m,capacity_num a m,?_,?_⟩
  · rintro x w ⟨hw,g⟩
    obtain ⟨z,hz,e,y⟩ := u x (past w) hw
    change Legal a (l x) (s x (past w)) w at g
    rw [funext y] at g
    exact ⟨_,⟨z,hz,rfl⟩,final_length a e,result_of_legal a e g⟩
  rintro x _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,y⟩ := v x z hz
  obtain ⟨z',_,e,t⟩ := u x w hw
  have : z' = z := List.ext_getElem? fun i => (t i).symm.trans (y i)
  subst z'
  obtain ⟨b,hb⟩ := legal_complete a e w
  refine ⟨joinBits w b,⟨?_,?_⟩,result_of_legal a e hb⟩
  · simpa only [past_join] using hw
  simpa only [past_join,funext y] using hb

theorem Describes.image {h : Word → Word} (p : PolyTime h)
    {R : A → Word → Prop} (d : Describes Γ R) : Describes Γ (Image R h) := by
  induction p generalizing R with
  | machine a t => exact machine_formula d a t
  | comp _ _ g f =>
    apply (g (f d)).eq
    intro x z
    simp [Image]

def HasFormula (L : Problem) :=
  ∃ (p q : Polynomial ℕ) (l : Literals Word), Query original l ∧
    ∀ x, x ∈ L ↔ ∃ w, Satisfied (p.eval x.length) (q.eval x.length) (l x) w

theorem cook {L : Problem} (h : NP L) : HasFormula L := by
  obtain ⟨r,V,⟨f,hf,v⟩,hv⟩ := h
  obtain ⟨F,⟨p,q,l,t,u⟩,e⟩ := ((certificate_source r).image hf).accept
  refine ⟨p,q,l,t,fun x => ?_⟩
  have a : x ∈ L ↔ Image (source r) f x [true] := by
    rw [hv]
    simp [Image,source,v]
  rw [a,e]
  exact exists_congr (u x)

end

end Xu.Complexity.Stack
