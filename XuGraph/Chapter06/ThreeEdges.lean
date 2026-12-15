import XuGraph.Chapter06.ThreeCharge

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
variable {L M : Multiset (Sym2 V)} {D H : Multiset (V × V)}

def bit (A : Finset V) (x : V) : ℕ := if x ∈ A then 1 else 0

@[simp] theorem bit_in (a : x ∈ A) : bit A x = 1 := if_pos a

@[simp] theorem bit_out (a : x ∉ A) : bit A x = 0 := if_neg a

def crosses (A : Finset V) := Sym2.lift
  ⟨fun x y : V => if x ∈ A ↔ y ∈ A then 0 else (1 : ℕ),
    fun x y => by simp only [iff_comm (a := x ∈ A)]⟩

@[simp] theorem crosses_mk (A : Finset V) (x y : V) :
    crosses A s(x,y) = if x ∈ A ↔ y ∈ A then 0 else 1 := rfl

def width (L : Multiset (Sym2 V)) (A : Finset V) := (L.map (crosses A)).sum

@[simp] theorem width_zero (A : Finset V) : width 0 A = 0 := by simp [width]

@[simp] theorem width_cons (e : Sym2 V) (L : Multiset (Sym2 V)) (A : Finset V) :
    width (e ::ₘ L) A = crosses A e + width L A := by simp [width]

@[simp] theorem width_add (L M : Multiset (Sym2 V)) (A : Finset V) :
    width (L+M) A = width L A + width M A := by simp [width]

def Within (L : Multiset (Sym2 V)) (S : Finset V) :=
  ∀ ⦃x y⦄, s(x,y) ∈ L → x ∈ S ∧ y ∈ S

theorem Within.full (h : Within L S) : width L S = 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons e L ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨a,b⟩ := h (Multiset.mem_cons_self _ _)
      simp [a,b,ih (fun _ _ m => h (Multiset.mem_cons_of_mem m))]

theorem Within.rest (h : Within (s(x,y) ::ₘ L) S) : Within L S :=
  fun _ _ m => h (Multiset.mem_cons_of_mem m)

theorem Within.add (h : Within L S) (a : x ∈ S) (b : y ∈ S) :
    Within (s(x,y) ::ₘ L) S := by
  intro u v t
  rcases Multiset.mem_cons.mp t with e|m
  · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [*]
  exact h m

theorem width_pos : 0 < width L A ↔ ∃ x ∈ A, ∃ y ∉ A, s(x,y) ∈ L := by
  constructor
  · induction L using Multiset.induction_on with
    | empty => simp
    | cons e L ih =>
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [width_cons,crosses_mk]
        split
        · intro t
          obtain ⟨z,a,w,b,m⟩ := ih (by omega)
          exact ⟨z,a,w,b,Multiset.mem_cons_of_mem m⟩
        · rename_i n
          intro _
          by_cases h : x ∈ A
          · exact ⟨x,h,y,by tauto,Multiset.mem_cons_self _ _⟩
          exact ⟨y,by tauto,x,h,Multiset.mem_cons.mpr (Or.inl Sym2.eq_swap)⟩
  rintro ⟨x,a,y,b,m⟩
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem m
  simp [a,b]

theorem width_compl (w : Within L S) : width L (S \ A) = width L A := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons e L ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨i,j⟩ := w (Multiset.mem_cons_self _ _)
      by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [i,j,a,b,ih w.rest]

def forget (D : Multiset (V × V)) : Multiset (Sym2 V) := D.map fun e => s(e.1,e.2)

@[simp] theorem forget_zero : forget (0 : Multiset (V × V)) = 0 := by simp [forget]

@[simp] theorem forget_cons (x y : V) (D : Multiset (V × V)) :
    forget ((x,y) ::ₘ D) = s(x,y) ::ₘ forget D := by simp [forget]

@[simp] theorem forget_add (D H : Multiset (V × V)) :
    forget (D+H) = forget D + forget H := by simp [forget]

theorem peel (e : forget D = s(x,y) ::ₘ L) :
    ∃ H, forget H = L ∧ (D = (x,y) ::ₘ H ∨ D = (y,x) ::ₘ H) := by
  have m : s(x,y) ∈ forget D := e.symm ▸ Multiset.mem_cons_self _ _
  obtain ⟨⟨u,v⟩,h,j⟩ := Multiset.mem_map.mp m
  obtain ⟨H,rfl⟩ := Multiset.exists_cons_of_mem h
  change s(u,v) = s(x,y) at j
  rw [forget_cons,j,Multiset.cons_inj_right] at e
  refine ⟨H,e,?_⟩
  rcases Sym2.eq_iff.mp j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end ModThree

end
end Xu
