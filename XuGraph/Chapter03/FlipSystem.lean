import XuGraph.Chapter03.FlagBound

namespace Xu.FlagCount
open Equiv

structure Trio (A : Type*) (h k : ℕ) where
  s : Fin 3 → Perm A
  twice : ∀ i x, s i (s i x) = x
  face : (s 0 * s 1)^h = 1
  corner : (s 1 * s 2)^k = 1
  edge : (s 2 * s 0)^2 = 1

namespace Trio
variable {A B : Type*} {h k v e f : ℕ} (S : Trio A h k) (T : Trio B h k)

def From (a : A) := ∀ P : A → Prop, P a → (∀ i x, P x → P (S.s i x)) → ∀ y, P y

theorem bounded [Fintype A] (shape : Solid) (c : shape.signature = (h,k,v,e,f)) {a : A}
    (conn : S.From a) : Fintype.card A ≤ 4*e := by
  apply flag_bound (a := a) (b := S.s 1 a) shape c _ _ S.face S.corner S.edge
  · ext
    simp only [Perm.mul_apply,S.twice,Perm.one_apply]
  intro g hp hq x y
  have m (i : Fin 3) (z : A) : g (S.s i z) = g (S.s 1 z) := by
    fin_cases i
    · simpa only [Perm.mul_apply,S.twice] using hp (S.s 1 z)
    · rfl
    · simpa only [Perm.mul_apply,S.twice] using (hq (S.s 2 z)).symm
  funext z
  exact (conn (fun w => g w = 0 ∧ g (S.s 1 w) = 0) ⟨x,y⟩ (by
    rintro i w ⟨u,l⟩
    exact ⟨(m i w).trans l,((m i (S.s i w)).symm.trans
      (congrArg g (S.twice i w))).trans u⟩) z).1

variable (a : A) (b : B)

def Together (x : A × B) : Prop :=
  ∀ P : A → B → Prop, P a b → (∀ i y z, P y z → P (S.s i y) (T.s i z)) → P x.1 x.2

abbrev Sync := {x // S.Together T a b x}

def start : S.Sync T a b := ⟨(a,b),fun _ t _ => t⟩

def move (i : Fin 3) (x : S.Sync T a b) : S.Sync T a b :=
  ⟨(S.s i x.val.1,T.s i x.val.2),fun P t u => u i _ _ (x.property P t u)⟩

theorem move_twice (i) : Function.Involutive (S.move T a b i) := by
  intro z
  exact Subtype.ext (Prod.ext (S.twice i _) (T.twice i _))

def act (i : Fin 3) : Perm (S.Sync T a b) :=
  Function.Involutive.toPerm _ (S.move_twice T a b i)

theorem pow_act (i j : Fin 3) (n : ℕ) (p : (S.s i * S.s j)^n = 1)
    (q : (T.s i * T.s j)^n = 1) : (S.act T a b i * S.act T a b j)^n = 1 := by
  ext z : 1
  have m (r : ℕ) : (((S.act T a b i * S.act T a b j)^r) z).val =
      (((S.s i * S.s j)^r) z.val.1,((T.s i * T.s j)^r) z.val.2) := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [pow_succ',Perm.mul_apply]
      change (S.s i (S.s j _), T.s i (T.s j _)) = _
      rw [ih]
  exact Subtype.ext ((m n).trans (by rw [p,q];rfl))

def joint : Trio (S.Sync T a b) h k where
  s := S.act T a b
  twice := S.move_twice T a b
  face := S.pow_act T a b 0 1 _ S.face T.face
  corner := S.pow_act T a b 1 2 _ S.corner T.corner
  edge := S.pow_act T a b 2 0 _ S.edge T.edge

theorem together_from : (S.joint T a b).From (S.start T a b) := by
  intro P p u z
  exact z.property (fun x y => ∀ m : S.Together T a b (x,y), P ⟨(x,y),m⟩)
    (fun _ => p) (by
      intro i x y h l
      have w : S.Together T a b (x,y) := by
        have t := (S.move T a b i ⟨_,l⟩).property
        simpa only [move,S.twice,T.twice] using t
      exact u i ⟨(x,y),w⟩ (h w)) z.property

theorem match_flags [Fintype A] [Fintype B] (shape : Solid) (c : shape.signature = (h,k,v,e,f))
    (x : S.From a) (y : T.From b) (p : Fintype.card A = 4*e) (q : Fintype.card B = 4*e) :
    ∃ g : A ≃ B, g a = b ∧ ∀ i u, g (S.s i u) = T.s i (g u) := by
  classical
  letI := Fintype.ofFinite (S.Sync T a b)
  let l : S.Sync T a b → A := fun w => w.val.1
  let r : S.Sync T a b → B := fun w => w.val.2
  have m : Function.Surjective l := x (fun i => ∃ w, l w = i)
    ⟨S.start T a b,rfl⟩ (by rintro i _ ⟨z,rfl⟩;exact ⟨S.move T a b i z,rfl⟩)
  have n : Function.Surjective r := y (fun i => ∃ w, r w = i)
    ⟨S.start T a b,rfl⟩ (by rintro i _ ⟨z,rfl⟩;exact ⟨S.move T a b i z,rfl⟩)
  have u := (S.joint T a b).bounded shape c (S.together_from T a b)
  let L := Equiv.ofBijective l ((Fintype.bijective_iff_surjective_and_card l).mpr
    ⟨m,le_antisymm (u.trans_eq p.symm) (Fintype.card_le_of_surjective l m)⟩)
  let R := Equiv.ofBijective r ((Fintype.bijective_iff_surjective_and_card r).mpr
    ⟨n,le_antisymm (u.trans_eq q.symm) (Fintype.card_le_of_surjective r n)⟩)
  let g := L.symm.trans R
  have k' (z) : g (l z) = r z := by
    change R (L.symm (L z)) = R z
    rw [L.symm_apply_apply]
  refine ⟨g,k' (S.start T a b),?_⟩
  intro i d
  obtain ⟨z,rfl⟩ := m d
  rw [k']
  exact k' (S.move T a b i z)

end Trio
end Xu.FlagCount
