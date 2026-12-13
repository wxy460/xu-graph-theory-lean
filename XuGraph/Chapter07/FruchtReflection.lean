import XuGraph.Chapter07.FruchtIsomorphism
import XuGraph.Chapter07.CayleyTriangle

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [CommGroup Γ] {f : Fin 1 → Γ}

open Point Edge

def reflect (f : Fin 1 → Γ) : Point Γ 1 → Point Γ 1
  | site x => center x⁻¹ 0 false
  | arm x _ false _ _ => site x⁻¹
  | arm x i true j h => arm (x * f i)⁻¹ i true j h

theorem reflect_twice (f : Fin 1 → Γ) : Function.Involutive (reflect f) := by
  rintro (x|⟨x,i,(_|_),j,h⟩)
  · simp [reflect,center]
  · obtain rfl := Fin.eq_zero i
    have d : j = 0 := Nat.eq_zero_of_le_zero h
    subst j
    simp [reflect,center]
  simp [reflect,mul_comm]

theorem reflect_edge (f : Fin 1 → Γ) (e : Edge Γ 1) :
    ∃ t, ends f t = (ends f e).map (reflect f) := by
  cases e with
  | bridge x i =>
    refine ⟨spoke (x * f i)⁻¹ i true,?_⟩
    simp [ends,center,tip,reflect,mul_comm]
  | spoke x i b =>
    obtain rfl := Fin.eq_zero i
    cases b
    · exact ⟨spoke x⁻¹ 0 false,Sym2.eq_swap⟩
    exact ⟨bridge (x * f 0)⁻¹ 0,rfl⟩
  | stick x i b j h =>
    cases b
    · obtain rfl := Fin.eq_zero i
      exact (Nat.not_lt_zero _ h).elim
    exact ⟨stick (x * f i)⁻¹ i true j h,rfl⟩

theorem reflect_adj {u v : Point Γ 1} (q : (graph f).Adj u v) :
    (graph f).Adj (reflect f u) (reflect f v) := by
  obtain ⟨e,h⟩ := q
  change ends f e = _ at h
  obtain ⟨t,m⟩ := reflect_edge f e
  rw [h] at m
  exact ⟨t,m⟩

def reflection (f : Fin 1 → Γ) : Aut f := by
  refine ⟨⟨reflect f,reflect f,reflect_twice f,reflect_twice f⟩,fun u v => ⟨reflect_adj,?_⟩⟩
  intro h
  have z : (graph f).Adj (reflect f (reflect f u)) (reflect f (reflect f v)) := reflect_adj h
  rwa [reflect_twice f u,reflect_twice f v] at z

theorem moves_site (f : Fin 1 → Γ) :
    (reflection f).val (site 1) = center 1 0 false := by
  change center (1 : Γ)⁻¹ 0 false = _
  rw [inv_one]

theorem extra (f : Fin 1 → Γ) : ¬Function.Surjective (extend f) := by
  intro q
  obtain ⟨p,e⟩ := q (reflection f)
  have h : site (p.val 1) = center 1 (0 : Fin 1) false :=
    (DFunLike.congr_fun (congrArg Subtype.val e) (site 1)).trans (moves_site f)
  cases h

theorem larger [Fintype Γ] (g : Generates (palette f)) :
    Fintype.card Γ < Fintype.card (Aut f) :=
  (Fintype.card_congr (colorIso g).toEquiv).trans_lt
    (Fintype.card_lt_of_injective_not_surjective _ (extend_injective f) (extra f))

theorem triangle : 3 < Fintype.card (Aut (fun _ : Fin 1 => Triangle.a)) := by
  have q : palette (fun _ : Fin 1 => Triangle.a) = Triangle.S := by
    ext x
    simp [palette,Triangle.S]
  exact larger (by rw [q];exact Triangle.gen)

end Frucht

end Cayley

end
end Xu
