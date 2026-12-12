import XuGraph.Chapter01.Wielandt
import XuGraph.Chapter01.ZeroPatterns

namespace Xu.ExtremalPowers
open Matrices Frobenius

abbrev Point (r : ℕ) := Fin (r+2)

def entries (r : ℕ) (b : Bool) (x y : Point r) : Bool :=
  decide (y.val = x.val+1 ∨ x.val = r+1 ∧ (y.val = 0 ∨ y.val = 1) ∨
    b = true ∧ x.val = r ∧ y.val = 0)

def A (r : ℕ) := binaryMatrix (entries r false)
def B (r : ℕ) := binaryMatrix (entries r true)
abbrev G (r : ℕ) (b : Bool) := diagram (entries r b)

variable (r : ℕ) (b : Bool) {x y : Point r}

theorem arc : (G r b).Arc x y ↔ y.val = x.val+1 ∨
    x.val = r+1 ∧ (y.val = 0 ∨ y.val = 1) ∨ b = true ∧ x.val = r ∧ y.val = 0 := by
  simp [G,diagram_arc,entries]

theorem ascend (h : x.val ≤ y.val) : (G r b).WalkAt x y (y.val-x.val) := by
  generalize e : y.val - x.val = k
  induction k generalizing x with
  | zero => exact (G r b).walk_zero_iff.mpr (Fin.ext (by omega))
  | succ k ih =>
    let z : Point r := ⟨x.val+1,by omega⟩
    have ez : z.val = x.val+1 := rfl
    exact (G r b).walk_succ.mpr ⟨z,(arc r b).mpr (.inl ez),ih (by omega) (by omega)⟩

theorem wrap (u v : Point r) (a : (G r b).Arc u v)
    (hx : x.val ≤ u.val) (hy : v.val ≤ y.val) :
    (G r b).WalkAt x y (u.val-x.val+1+(y.val-v.val)) :=
  ((ascend r b hx).join ((G r b).walk_one.mpr a)).join (ascend r b hy)

theorem around (x y : Point r) :
    (G r b).WalkAt x y (r+2-x.val+y.val) := by
  have a : (G r b).Arc (Fin.last (r+1)) 0 :=
    (arc r b).mpr (.inr (.inl ⟨rfl,.inl rfl⟩))
  have p := wrap r b _ _ a (x := x) (y := y) (Fin.le_last x) (Fin.zero_le y)
  convert p using 1
  simp only [Fin.val_last,Fin.val_zero]
  omega

theorem strong : (G r b).Strong := by
  intro x y
  obtain ⟨p,_⟩ := around r b x y
  exact p.reach

theorem long (x : Point r) : (G r b).WalkAt x x (r+2) := by
  have w := around r b x x
  rwa [Nat.sub_add_cancel x.isLt.le] at w

theorem short (x : Point r) (h : 0 < x.val ∨ b = true) :
    (G r b).WalkAt x x (r+1) := by
  by_cases pos : 0 < x.val
  · let u : Point r := ⟨1,by omega⟩
    have a : (G r b).Arc (Fin.last (r+1)) u :=
      (arc r b).mpr (.inr (.inl ⟨rfl,.inr rfl⟩))
    have p := wrap r b _ _ a (x := x) (y := x) (Fin.le_last x) pos
    convert p using 1
    simp only [Fin.val_last,u]
    omega
  let u : Point r := ⟨r,by omega⟩
  have a : (G r b).Arc u 0 := (arc r b).mpr (.inr (.inr ⟨h.resolve_left pos,rfl,rfl⟩))
  have p := wrap r b _ _ a (x := x) (y := x) (by change x.val ≤ r;omega) (Fin.zero_le x)
  convert p using 1
  simp only [Fin.val_zero,u]
  omega

theorem primitive : (G r b).Primitive := by
  let x : Point r := ⟨1,by omega⟩
  have u := (G r b).closed_dvd (short r b x (.inl Nat.one_pos))
  have v := (G r b).closed_dvd (long r b x)
  exact (G r b).primitive_of_period (strong r b)
    (Nat.dvd_one.mp ((Nat.dvd_add_iff_right u).mpr v))

theorem upper_A : (G r false).exponent ≤ (r+1)^2+1 := by
  have e : (G r false).order = r+2 := Fintype.card_fin _
  simpa only [e,Nat.add_sub_cancel] using
    (G r false).wielandt (primitive _ _) (by rw [e];omega)

theorem coprime : (r+2).Coprime (r+1) :=
  Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

theorem tail : Tail {r+2,r+1} ((r+1)*r) := by
  have g : Nat.setGcd {r+2,r+1} = 1 := by
    have a := Nat.setGcd_dvd_of_mem (show r+2 ∈ ({r+2,r+1} : Set ℕ) by simp)
    have b := Nat.setGcd_dvd_of_mem (show r+1 ∈ ({r+2,r+1} : Set ℕ) by simp)
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right b).mpr a)
  simpa only [pair (coprime r) (by omega) (by omega),Nat.add_sub_cancel] using conductor_tail g

theorem upper_B : (G r true).exponent ≤ (r+1)^2 := by
  apply (G r true).exponent_le (by positivity)
  intro x y
  obtain ⟨k,le,w⟩ := (G r true).walk_short (strong _ _) x y
  rw [show (G r true).order = r+2 from Fintype.card_fin _] at le
  have ge : (r+1)*r ≤ (r+1)^2-k := by
    rw [pow_two,Nat.mul_succ]
    omega
  have h := tail r _ ge
  obtain ⟨i,j,e⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp h
  simp only [smul_eq_mul] at e
  have p := (((long r true x).iterate i).join
    ((short r true x (.inr rfl)).iterate j)).join w
  rw [e,Nat.sub_add_cancel (by rw [pow_two,Nat.mul_succ];omega)] at p
  exact p

theorem jumps {k : ℕ} (w : (G r b).WalkAt x y k) :
    ∃ m ∈ sums {r+2,r+1}, k+x.val = y.val+m := by
  induction k generalizing x with
  | zero =>
    obtain rfl := (G r b).walk_zero_iff.mp w
    exact ⟨0,(sums _).zero_mem,by omega⟩
  | succ k ih =>
    obtain ⟨z,a,p⟩ := (G r b).walk_succ.mp w
    obtain ⟨m,hm,e⟩ := ih p
    have add (i : ℕ) (hi : i ∈ ({r+2,r+1} : Set ℕ)) :
        m+i ∈ sums {r+2,r+1} := (sums _).add_mem hm (AddSubmonoid.subset_closure hi)
    rcases (arc r b).mp a with l | ⟨l,h|h⟩ | ⟨_,l,h⟩
    · exact ⟨m,hm,by omega⟩
    · exact ⟨_,add (r+2) (by simp),by omega⟩
    · exact ⟨_,add (r+1) (by simp),by omega⟩
    · exact ⟨_,add (r+1) (by simp),by omega⟩

theorem gap (p : 0 < r) : (r+1)*r-1 ∉ sums {r+2,r+1} := by
  have h := missing_pair (coprime r) (by omega) (by omega)
  rwa [show (r+2)*(r+1)-(r+2)-(r+1) = (r+1)*r-1 by
    simp only [Nat.mul_succ,Nat.add_mul,Nat.one_mul];omega] at h

theorem lower_A : (r+1)^2+1 ≤ (G r false).exponent := by
  obtain ⟨p,h⟩ := (G r false).exponent_spec (primitive _ _)
  by_contra! lt
  have w := (G r false).all_later p h (show (G r false).exponent ≤ (r+1)^2 by omega) 0 0
  rw [show (r+1)^2 = ((r+1)^2-1)+1 from (Nat.sub_add_cancel (show 1 ≤ (r+1)^2 by exact Nat.one_le_iff_ne_zero.mpr (by positivity))).symm] at w
  obtain ⟨z,w,e⟩ := (G r false).walk_add.mp w
  have a := (arc r false).mp ((G r false).walk_one.mp e)
  simp at a
  obtain ⟨m,hm,j⟩ := jumps _ _ w
  simp only [Fin.val_zero,pow_two,Nat.mul_succ] at j
  have pos : 0 < r := by
    by_contra! t
    have zero : (r+1)*r = 0 := by rw [Nat.eq_zero_of_le_zero t,mul_zero]
    omega
  exact gap r pos ((show m = (r+1)*r-1 by omega) ▸ hm)

theorem lower_B : (r+1)^2 ≤ (G r true).exponent := by
  obtain ⟨p,h⟩ := (G r true).exponent_spec (primitive _ _)
  by_contra! lt
  have pos : 0 < r := by
    by_contra! t
    have one : (r+1)^2 = 1 := by rw [Nat.eq_zero_of_le_zero t];decide
    omega
  have w := (G r true).all_later p h (show (G r true).exponent ≤ (r+1)^2-1 by omega)
    0 (Fin.last (r+1))
  obtain ⟨m,hm,e⟩ := jumps _ _ w
  simp only [Fin.val_zero,Fin.val_last,pow_two,Nat.mul_succ] at e
  exact gap r pos ((show m = (r+1)*r-1 by omega) ▸ hm)

theorem exponent_A : Primitive (A r) ∧ exponent (A r) = (r+1)^2+1 := by
  rw [A,binary_primitive,binary_exponent]
  exact ⟨primitive _ _,le_antisymm (upper_A r) (lower_A r)⟩

theorem exponent_B : Primitive (B r) ∧ exponent (B r) = (r+1)^2 := by
  rw [B,binary_primitive,binary_exponent]
  exact ⟨primitive _ _,le_antisymm (upper_B r) (lower_B r)⟩

end Xu.ExtremalPowers
