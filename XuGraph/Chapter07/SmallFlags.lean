import XuGraph.Chapter07.IncidenceSeed

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def parts (a b : ℕ) : SimpleGraph (Fin a × Fin b) where
  Adj x y := x.1 ≠ y.1
  symm _ _ := Ne.symm
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel (parts m n).Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))

theorem parts_paired (a b : ℕ) : Paired (parts a b).Adj := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨u,g⟩ ⟨v,h⟩ f l
  obtain ⟨p,m,n⟩ := pair_perm (show x ≠ y from f) (show u ≠ v from l)
  let q (z : Fin a) := if z = x then Equiv.swap i g else Equiv.swap j h
  let e := (Equiv.prodCongrRight q).trans (Equiv.prodCongr p (Equiv.refl _))
  refine ⟨e,fun x y => not_congr p.injective.eq_iff.symm,?_,?_⟩
  · simp [e,q,m]
  have t : y ≠ x := Ne.symm f
  simp [e,q,n,t]

def rook : SimpleGraph (Fin 3 × Fin 3) where
  Adj x y := (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm _ _ := by simp only [ne_eq,eq_comm];exact id
  loopless := ⟨by simp⟩

instance : DecidableRel rook.Adj := by unfold rook;intro x y;dsimp;infer_instance

theorem rook_paired : Paired rook.Adj := by
  have row (x y i : Fin 3) (h : x ≠ y) :
      ∃ p : Equiv.Perm (Fin 3 × Fin 3), (∀ a b, rook.Adj a b ↔ rook.Adj (p a) (p b)) ∧
        p (x,i) = (0,0) ∧ p (y,i) = (1,0) := by
    obtain ⟨p,l,r⟩ := pair_perm h (show (0 : Fin 3) ≠ 1 by decide)
    refine ⟨Equiv.prodCongr p (Equiv.swap i 0),fun a b => ?_,by simp [l],by simp [r]⟩
    simp [rook]
  have base (a b) (h : rook.Adj a b) :
      ∃ p : Equiv.Perm (Fin 3 × Fin 3), (∀ a b, rook.Adj a b ↔ rook.Adj (p a) (p b)) ∧
        p a = (0,0) ∧ p b = (1,0) := by
    rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    change (x ≠ y ∧ i = j) ∨ (x = y ∧ i ≠ j) at h
    rcases h with ⟨f,rfl⟩ | ⟨rfl,f⟩
    · exact row x y i f
    obtain ⟨p,g,l,r⟩ := row i j x f
    refine ⟨(Equiv.prodComm _ _).trans p,fun a b => Iff.trans ?_ (g _ _),l,r⟩
    simp [rook,and_comm,or_comm]
  intro x y u v f g
  obtain ⟨p,h,i,j⟩ := base x y f
  obtain ⟨q,l,m,n⟩ := base u v g
  refine ⟨p.trans q.symm,?_,q.symm_apply_eq.mpr (i.trans m.symm),q.symm_apply_eq.mpr (j.trans n.symm)⟩
  intro a b
  rw [h a b,l (p.trans q.symm a)]
  simp

theorem seed5 : Seed (incidence (parts 5 1)) 5 4 := by
  apply incidence_seed _ (parts_paired _ _) <;> decide +kernel

theorem seed6 : Seed (incidence (parts 3 2)) 6 4 := by
  apply incidence_seed _ (parts_paired _ _) <;> decide +kernel

theorem seed8 : Seed (incidence (parts 2 4)) 8 4 := by
  apply incidence_seed _ (parts_paired _ _) <;> decide +kernel

theorem seed9 : Seed (incidence rook) 9 4 := by
  apply incidence_seed _ rook_paired <;> decide +kernel

end Flags

end
end Xu
