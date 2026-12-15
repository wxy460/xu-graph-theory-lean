import XuGraph.Chapter06.KocholReduce

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}
variable {a b c d : V} {C : Finset V}

def splice (P : ModThree.Task V) (x a b c d : V) (L : Multiset (Sym2 V)) : ModThree.Task V where
  nodes := P.nodes.erase x
  edges := s(a,b) ::ₘ remaining x d s(c,d) L
  plus v := P.plus v + if c = v then P.plus x else 0
  minus v := P.minus v + if c = v then P.minus x else 0
  want := 0

theorem splice_off (P : ModThree.Task V) (x a b c d : V) (L : Multiset (Sym2 V)) (A : Finset V) :
    (splice P x a b c d L).off A = P.off A + if c ∈ A then P.off {x} else 0 := by
  simp only [off_sums,splice,sum_add_distrib,sum_ite_eq,Nat.cast_add]
  by_cases i : c ∈ A <;> simp [i]
  abel

theorem splice_total (P : ModThree.Task V) (x a b c d : V) (L : Multiset (Sym2 V)) (A : Finset V) :
    (splice P x a b c d L).total A = P.total A + if c ∈ A then P.total {x} else 0 := by
  simp only [total_sums,splice,sum_add_distrib,sum_ite_eq]
  by_cases i : c ∈ A <;> simp [i]
  omega

theorem Star.smaller (h : Star P x a b c d L) :
    (splice P x a b c d L).weight < P.weight := by
  simp only [ModThree.Task.weight,splice,h.eqn,spokes,Multiset.card_cons,card_erase_of_mem h.loc,
    remaining]
  split <;> try simp
  all_goals omega

theorem Star.valid (h : Star P x a b c d L) (r : Ready P)
    (j : ∀ A, Piece (P.nodes.erase x) A →
      4 ≤ width L A + P.total A + crosses A s(a,b) + crosses A s(c,d)) :
    Ready (splice P x a b c d L) := by
  have i := h.third
  have t := h.loc
  constructor
  · change Within (s(a,b) ::ₘ remaining x d s(c,d) L) (P.nodes.erase x)
    apply Within.add _ h.first h.second
    unfold remaining
    split
    · exact h.rest
    next n => exact h.rest.add i (mem_erase.mpr ⟨n,h.last⟩)
  · rw [splice_off,show (splice P x a b c d L).nodes = P.nodes.erase x from rfl,if_pos i,
      off_one,off,sum_erase_add _ _ t]
    exact r.balance
  · have w : (splice P x a b c d L).total (splice P x a b c d L).nodes = P.total P.nodes := by
      rw [splice_total,show (splice P x a b c d L).nodes = P.nodes.erase x from rfl,if_pos i,
        total_one,total,sum_erase_add _ _ t]
      rfl
    rw [w]
    exact r.top
  intro A k
  have n : x ∉ A := fun m => notMem_erase _ _ (k.1 m)
  have g := j A k
  rw [degree,splice_total,h.outside]
  change 4 ≤ width (s(a,b) ::ₘ remaining x d s(c,d) L) A + _
  by_cases e : d = x
  · subst d
    by_cases o : c ∈ A <;> simp [remaining,n,o] at g ⊢ <;> omega
  simp [remaining,e] at g ⊢
  omega

theorem join_darts (x : V) (f : forget I = s(a,b) ::ₘ L) :
    ∃ J, forget J = s(x,a) ::ₘ s(x,b) ::ₘ L ∧ ∀ A, net J A = net I A := by
  obtain ⟨H,i,w⟩ := peel f
  rcases w with rfl|rfl
  · refine ⟨(a,x) ::ₘ (x,b) ::ₘ H,?_,fun A => ?_⟩
    · rw [forget_cons,forget_cons,i,Sym2.eq_swap (a:=a) (b:=x)]
    rw [net_cons,net_cons,net_cons]
    abel
  refine ⟨(x,a) ::ₘ (b,x) ::ₘ H,?_,fun A => ?_⟩
  · rw [forget_cons,forget_cons,i,Sym2.eq_swap (a:=b) (b:=x)]
  rw [net_cons,net_cons,net_cons]
  abel

theorem Star.restore (h : Star P x a b c d L) (f : forget I = remaining x d s(c,d) L) :
    ∃ J, forget J = s(x,c) ::ₘ remaining x d s(x,d) L ∧ ∀ A, x ∉ A →
      net J A = net I A + if c ∈ A then P.off {x} else 0 := by
  have r := h.outside
  rw [total_one] at r
  by_cases e : d = x
  · rw [if_pos e] at r
    rw [remaining,if_pos e] at f ⊢
    rcases (by omega : P.plus x = 1 ∧ P.minus x = 0 ∨ P.plus x = 0 ∧ P.minus x = 1) with
      ⟨p,q⟩|⟨p,q⟩
    · refine ⟨(c,x) ::ₘ I,by rw [forget_cons,f,Sym2.eq_swap],fun A n => ?_⟩
      by_cases u : c ∈ A <;> simp [n,p,q,u,add_comm]
    refine ⟨(x,c) ::ₘ I,by rw [forget_cons,f],fun A n => ?_⟩
    by_cases u : c ∈ A <;> simp [n,p,q,u,add_comm]
  rw [remaining,if_neg e] at f ⊢
  obtain ⟨J,j,k⟩ := join_darts x f
  rw [if_neg e] at r
  exact ⟨J,j,fun A _ => by simp [k,(by omega : P.plus x = 0),(by omega : P.minus x = 0)]⟩

theorem Star.back (h : Star P x a b c d L) (r : Ready P) (u : Solved (splice P x a b c d L)) :
    Solved P := by
  obtain ⟨D,f,g⟩ := u
  obtain ⟨H,i,l⟩ := peel (x := a) (y := b)
    (show forget D = s(a,b) ::ₘ remaining x d s(c,d) L from f)
  obtain ⟨J,j,k⟩ := h.restore i
  obtain ⟨Y,y,z⟩ : ∃ Y, forget Y = s(a,b) ::ₘ s(x,c) ::ₘ remaining x d s(x,d) L ∧
      ∀ A, x ∉ A → net Y A = net D A + if c ∈ A then P.off {x} else 0 := by
    rcases l with rfl|rfl
    · exact ⟨(a,b) ::ₘ J,by rw [forget_cons,j],fun A n => by rw [net_cons,net_cons,k A n,add_assoc]⟩
    exact ⟨(b,a) ::ₘ J,by rw [forget_cons,j,Sym2.eq_swap],fun A n => by
      rw [net_cons,net_cons,k A n,add_assoc]⟩
  obtain ⟨T,t,v⟩ := join_darts x y
  apply r.last (t.trans h.eqn.symm) h.loc
  intro w b₁ b₂
  have e := g w (mem_erase.mpr ⟨b₂,b₁⟩)
  rw [splice_off] at e
  rw [v,z _ (by simpa using b₂.symm),add_assoc,add_comm _ (P.off _)]
  exact e

theorem Obstruction.dense (h : Obstruction P) (r : Piece P.nodes A) : 5 ≤ P.degree A := by
  by_cases s : 1 < #A
  · exact h.large r s
  obtain ⟨x,rfl⟩ := (card_eq_one (s := A)).mp (by have := card_pos.mpr r.2.1; omega)
  by_contra! w
  have m : x ∈ P.nodes := singleton_subset_iff.mp r.1
  obtain ⟨_,_,_,_,_,j⟩ := h.spokes m (by have := h.cuts r; omega)
  obtain ⟨_,_,_,i,q⟩ := j.selected h.toReady
  exact h.bad (i.back h.toReady (h.less _ (i.valid h.toReady q) i.smaller))

end Kochol

end
end Xu
