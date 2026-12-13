import XuGraph.Chapter07.OrbitDegrees

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

def DeleteIso (R : V → V → Prop) (x y : V) : Prop :=
  ∃ p : {u // u ≠ x} ≃ {v // v ≠ y}, ∀ u v : {a // a ≠ x}, R u v ↔ R (p u) (p v)

def SameDeletions (R : V → V → Prop) := ∀ x y, DeleteIso R x y

variable {R : V → V → Prop}

theorem delete_iff_perm : DeleteIso R x y ↔
    ∃ p : Equiv.Perm V, p x = y ∧ ∀ u, u ≠ x → ∀ v, v ≠ x → (R u v ↔ R (p u) (p v)) := by
  constructor
  · rintro ⟨q,t⟩
    let p := (Equiv.optionSubtypeNe x).symm.trans
      ((Equiv.optionCongr q).trans (Equiv.optionSubtypeNe y))
    have m (a) : p (Equiv.optionSubtypeNe x a) =
        Equiv.optionSubtypeNe y (a.map q) := by simp only [p,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
    refine ⟨p,m none,fun u i v j => ?_⟩
    have s (a : {u // u ≠ x}) : p a = (q a).val := m (some a)
    rw [s ⟨u,i⟩,s ⟨v,j⟩]
    exact t ⟨u,i⟩ ⟨v,j⟩
  rintro ⟨p,rfl,t⟩
  exact ⟨p.subtypeEquiv (fun _ => not_congr p.injective.eq_iff.symm),
    fun u v => t u u.property v v.property⟩

theorem PointSimilar.erase (h : PointSimilar R x y) : DeleteIso R x y := by
  obtain ⟨p,rfl⟩ := h
  exact delete_iff_perm.mpr ⟨p.val,rfl,fun u _ v _ => p.property u v⟩

theorem PointTransitive.deletions (h : PointTransitive R) : SameDeletions R :=
  fun _ _ => (h _ _).erase

namespace DeleteIso

def bit (R : V → V → Prop) (u v : V) : ℕ := if R u v then 1 else 0

theorem bit_iff {u v a b : V} :
    bit R u v = bit R a b ↔ (R u v ↔ R a b) := by
  by_cases h : R u v <;> by_cases k : R a b <;> simp [bit,h,k]

variable [Fintype V]

theorem sum_except (x : V) (f : V → ℕ) :
    (∑ u : {v // v ≠ x}, f u) + f x = ∑ v, f v := by
  rw [← sum_subtype (univ.erase x) (p := (· ≠ x)) (fun _ => by simp) f,
    sum_erase_add _ _ (mem_univ _)]

theorem row (R : V → V → Prop) (u : V) : (∑ v, bit R u v) = countRow R u := by
  rw [countRow,card_filter]
  rfl

def mass (R : V → V → Prop) (x : V) :=
  ∑ u : {v // v ≠ x}, ∑ v : {v // v ≠ x}, bit R u v

theorem mass_eq (d : DeleteIso R x y) : mass R x = mass R y := by
  obtain ⟨p,t⟩ := d
  exact Fintype.sum_equiv p _ _ fun u => Fintype.sum_equiv p _ _ fun v =>
    bit_iff.mpr (t u v)

theorem deleted_sum (r : ∀ a, ¬R a a) (x : V) :
    mass R x + countRow (flip R) x + countRow R x = ∑ u, countRow R u := by
  have c := sum_except x (fun u => bit R u x)
  rw [show bit R x x = 0 from if_neg (r x),add_zero] at c
  rw [mass,← row (flip R),← show (∑ u, bit R u x) = ∑ u, bit (flip R) x u from rfl,
    ← c,← sum_add_distrib,← sum_except x (countRow R)]
  congr 1
  exact sum_congr rfl fun u _ => (sum_except x (bit R u)).trans (row R u)

theorem totals (d : DeleteIso R x y) (r : ∀ a, ¬R a a) :
    countRow (flip R) x + countRow R x = countRow (flip R) y + countRow R y := by
  have a := deleted_sum r x
  have b := deleted_sum r y
  rw [d.mass_eq] at a
  omega

theorem restore (p : Equiv.Perm V) (u : V)
    (h : ∀ v, v ≠ x → (R u v ↔ R (p u) (p v)))
    (c : countRow R u = countRow R (p u)) : R u x ↔ R (p u) (p x) := by
  have e : (∑ v, bit R (p u) (p v)) = ∑ v, bit R (p u) v :=
    Fintype.sum_equiv p _ _ fun _ => rfl
  rw [← row,← row,← e,← sum_except x,← sum_except x (fun v => bit R (p u) (p v))] at c
  have t : (∑ v : {v // v ≠ x}, bit R u v) = ∑ v : {v // v ≠ x}, bit R (p u) (p v) :=
    sum_congr rfl fun v _ => bit_iff.mpr (h v v.property)
  rw [t] at c
  exact bit_iff.mp (Nat.add_left_cancel c)

theorem extend (d : DeleteIso R x y) (r : ∀ a, ¬R a a)
    (c : ∀ a b, countRow R a = countRow R b)
    (b : ∀ a b, countRow (flip R) a = countRow (flip R) b) : PointSimilar R x y := by
  obtain ⟨p,rfl,t⟩ := delete_iff_perm.mp d
  refine ⟨⟨p,fun u v => ?_⟩,rfl⟩
  by_cases i : u = x
  · subst u
    by_cases j : v = x
    · subst v;exact iff_of_false (r _) (r _)
    exact restore (R := flip R) p v (fun a h => t a h v j) (b _ _)
  by_cases j : v = x
  · subst v;exact restore p u (t u i) (c _ _)
  exact t u i v j

end DeleteIso

theorem deletions_iff [Fintype V] (r : ∀ a, ¬R a a)
    (b : ∀ a, countRow R a = countRow (flip R) a) :
    SameDeletions R ↔ PointTransitive R := by
  refine ⟨fun t => ?_,PointTransitive.deletions⟩
  have c (u v : V) : countRow R u = countRow R v := by
    have d := (t u v).totals r
    rw [← b,← b] at d
    omega
  exact fun x y => (t x y).extend r c fun u v => (b u).symm.trans ((c _ _).trans (b v))

end
end Xu
