import XuGraph.Chapter06.ThreeEdges

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
variable {L M : Multiset (Sym2 V)} {D H : Multiset (V × V)}

def rise (D : Multiset (V × V)) (x : V) := (D.map Prod.fst).count x
def fall (D : Multiset (V × V)) (x : V) := (D.map Prod.snd).count x

def net (D : Multiset (V × V)) (A : Finset V) : R :=
  (↑(∑ x ∈ A, rise D x) : R) - ↑(∑ x ∈ A, fall D x)

theorem sum_bit (A : Finset V) (x : V) : (∑ y ∈ A, if x=y then 1 else 0) = bit A x := by
  simp [bit]

theorem rise_cons (A : Finset V) (x y : V) (D : Multiset (V × V)) :
    ∑ z ∈ A, rise ((x,y) ::ₘ D) z = bit A x + ∑ z ∈ A, rise D z := by
  simp only [rise,Multiset.map_cons,Multiset.count_cons,sum_add_distrib]
  simp [bit,eq_comm,add_comm]

theorem fall_cons (A : Finset V) (x y : V) (D : Multiset (V × V)) :
    ∑ z ∈ A, fall ((x,y) ::ₘ D) z = bit A y + ∑ z ∈ A, fall D z := by
  simp only [fall,Multiset.map_cons,Multiset.count_cons,sum_add_distrib]
  simp [bit,eq_comm,add_comm]

@[simp] theorem net_zero (A : Finset V) : net 0 A = 0 := by simp [net,rise,fall]

@[simp] theorem net_cons (A : Finset V) (x y : V) (D : Multiset (V × V)) :
    net ((x,y) ::ₘ D) A = (bit A x : R) - bit A y + net D A := by
  rw [net,rise_cons,fall_cons,net,Nat.cast_add,Nat.cast_add]
  abel

@[simp] theorem net_add (A : Finset V) (D H : Multiset (V × V)) :
    net (D+H) A = net D A + net H A := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons e D h =>
    rcases e with ⟨u,v⟩
    rw [Multiset.cons_add,net_cons,h,net_cons,add_assoc]

theorem net_full (w : Within (forget D) S) : net D S = 0 := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons e D ih =>
    rcases e with ⟨x,y⟩
    rw [forget_cons] at w
    obtain ⟨a,b⟩ := w (Multiset.mem_cons_self _ _)
    simp [a,b,ih w.rest]

theorem net_outside (w : Within (forget D) S) (h : x ∉ S) : net D {x} = 0 := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons e D ih =>
    rcases e with ⟨a,b⟩
    rw [forget_cons] at w
    obtain ⟨u,v⟩ := w (Multiset.mem_cons_self _ _)
    have ax : a ≠ x := fun e => h (e ▸ u)
    have bx : b ≠ x := fun e => h (e ▸ v)
    simp [bit,ax,bx,ih w.rest]

def oppose (D : Multiset (V × V)) := D.map Prod.swap

@[simp] theorem forget_oppose (D : Multiset (V × V)) : forget (oppose D) = forget D := by
  simp only [oppose,forget,Multiset.map_map]
  exact Multiset.map_congr rfl (fun _ _ => Sym2.eq_swap)

@[simp] theorem net_oppose (A : Finset V) (D : Multiset (V × V)) : net (oppose D) A = -net D A := by
  simp only [net,oppose,rise,fall,Multiset.map_map,neg_sub]
  rfl

def send (q : V → V) (D : Multiset (V × V)) := D.map (Prod.map q q)

theorem retrieve (q : V → V) (a : forget D = L.map (Sym2.map q)) :
    ∃ H, forget H = L ∧ send q H = D := by
  induction L using Multiset.induction_on generalizing D with
  | empty =>
    have t := congrArg Multiset.card a
    simp only [forget,Multiset.card_map,Multiset.card_zero,Multiset.card_eq_zero] at t
    exact ⟨0,forget_zero,by simp [t,send]⟩
  | cons e L ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Multiset.map_cons,Sym2.map_mk] at a
      obtain ⟨H,m,b⟩ := peel a
      obtain ⟨T,t,u⟩ := ih m
      rcases b with rfl|rfl
      · exact ⟨(x,y) ::ₘ T,by rw [forget_cons,t],by simp [← u,send]⟩
      exact ⟨(y,x) ::ₘ T,by rw [forget_cons,t,Sym2.eq_swap (a:=y)],by simp [← u,send]⟩

theorem net_send (q : V → V) (w : Within (forget D) S) (A : Finset V) :
    net (send q D) A = net D (S.filter fun x => q x ∈ A) := by
  induction D using Multiset.induction_on with
  | empty => simp [send]
  | cons e D ih =>
    rcases e with ⟨x,y⟩
    rw [forget_cons] at w
    obtain ⟨a,b⟩ := w (Multiset.mem_cons_self _ _)
    rw [show send q ((x,y) ::ₘ D) = (q x,q y) ::ₘ send q D from Multiset.map_cons _ _ _,
      net_cons,ih w.rest,net_cons]
    simp [bit,a,b]

end ModThree

end
end Xu
