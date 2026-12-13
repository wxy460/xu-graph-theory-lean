import XuGraph.Chapter06.ColorPotentials

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph

def fromColors (D : DGraph V E) (s : E → ℝ) (c : V → Fin k) (e : E) : ℤ :=
  signValue s e * D.tension (fun x => (c x).val) e

theorem colors_size (s : E → ℝ) (c : V → Fin k) (e : E) :
    |D.fromColors s c e| = |((c (D.tail e)).val : ℤ) - (c (D.head e)).val| :=
  sign_size _ _ _

namespace Coherent
variable {K : DGraph W E} {s : E → ℝ}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W]

omit [Fintype W] in
theorem flow (h : D.Coherent K s) {c : V → Fin k} (p : D.underlying.Proper k c) :
    K.NZFlow k (D.fromColors s c) := by
  have u := h.choose
  refine ⟨⟨?_,fun e => ?_⟩,fun e => ?_⟩
  · have b := h.image (fun v => (c v).val)
    simpa only [IntegerFlow,fromColors,tension,Int.cast_mul,Int.cast_sub,
      sign_cast u,Int.cast_natCast,potentialDiff] using b
  · rw [colors_size,abs_lt]
    have i := (c (D.tail e)).isLt
    have j := (c (D.head e)).isLt
    omega
  have t := p (D.tail e) (D.head e) ⟨e,rfl⟩
  have n : (c (D.tail e)).val ≠ (c (D.head e)).val := fun r => t (Fin.ext r)
  rw [← abs_ne_zero,colors_size,abs_ne_zero]
  omega

theorem potential (h : D.Coherent K s) (b : K.IntegerFlow f) :
    ∃ p, ∀ i, D.tension p i = signValue s i * f i := by
  let t (i : E) := signValue s i * f i
  have r : D.CutVector (fun i => (t i : ℝ)) := by
    have u := h.choose
    simpa only [t,Int.cast_mul,sign_cast u] using (Coherent.dual K D h.other (K.mem_cycleSpace.mpr b))
  obtain ⟨p,m⟩ := integer_potential r
  exact ⟨p,fun i => congrFun m i⟩

theorem color (h : D.Coherent K s) (pos : 0 < k) (x : V) (b : K.NZFlow k f) :
    ∃ c : V → Fin k, D.underlying.Proper k c ∧ (c x).val = 0 ∧
      ∀ e, (c (D.tail e)).val - ((c (D.head e)).val : ℤ) ≡ signValue s e * f e [ZMOD (k : ℤ)] := by
  obtain ⟨p,u⟩ := h.potential b.1.1
  obtain ⟨c,t,a⟩ := residue_colors (D := D) pos p x
  refine ⟨c,proper_of_tension ?_ ?_ a,t,fun i => by rw [← u]; exact a i⟩
  · intro i
    rw [u,← abs_ne_zero,sign_size,abs_ne_zero]
    exact b.2 _
  intro i
  rw [u,sign_size]
  exact b.1.2 i

theorem color_iff (h : D.Coherent K s) (pos : 0 < k) :
    D.underlying.Colorable k ↔ K.underlying.HasNZFlow k := by
  rw [UGraph.IsOrientation.nz_iff (G := K.underlying) (D := K) rfl]
  constructor
  · rintro ⟨_,p⟩
    exact ⟨_,h.flow p⟩
  rintro ⟨f,t⟩
  obtain ⟨x⟩ := D.vertices
  obtain ⟨c,q,_⟩ := h.color pos x t
  exact ⟨c,q⟩

end Coherent
end DGraph

end
end Xu
