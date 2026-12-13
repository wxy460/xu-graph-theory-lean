import XuGraph.Chapter06.EdgeValues

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open RoundRobin

namespace RoundPairs

variable {t : ℕ}

def seat (i : Fin (t+1)) : Bool → Option (Slot t)
  | false => if i.val = 0 then none else some (i.val : Slot t)
  | true => some (-(i.val : Slot t))

theorem separate {i j : Fin (t+1)} {b d : Bool} (a : seat i b = seat j d) : i = j ∧ b = d := by
  have small (x : Fin (t+1)) : ((x.val : Slot t)).val = x.val :=
    ZMod.val_natCast_of_lt (by omega)
  have inj {x y : Fin (t+1)} (h : (x.val : Slot t) = y.val) : x = y := Fin.ext
    (by rw [← small x,h,small])
  have opp {x y : Fin (t+1)} (h : (x.val : Slot t) = -(y.val : Slot t)) : x.val = 0 := by
    have m : ((x.val+y.val : ℕ) : Slot t) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
    have w := congrArg ZMod.val m
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at w
    omega
  cases b <;> cases d <;> simp only [seat] at a
  · by_cases e : i.val = 0 <;> by_cases f : j.val = 0 <;> simp [e,f] at a
    · exact ⟨Fin.ext (by omega),rfl⟩
    exact ⟨inj a,rfl⟩
  · split at a
    · contradiction
    exact False.elim (by have := opp (Option.some.inj a); omega)
  · split at a
    · contradiction
    exact False.elim (by have := opp (Option.some.inj a.symm); omega)
  exact ⟨inj (neg_inj.mp (Option.some.inj a)),rfl⟩

theorem paired (i : Fin (t+1)) (b : Bool) : label (seat i b) (seat i (!b)) = 0 := by
  have w : label (seat i false) (seat i true) = 0 := by
    by_cases h : i.val = 0 <;> simp [seat,h,label]
  cases b
  · exact w
  exact (RoundRobin.symm _ _).trans w

theorem skip_zero {i j : Fin (t+1)} (d : i ≠ j) (a b : Bool) : label (seat i a) (seat j b) ≠ 0 := by
  intro e
  have n : seat i a ≠ seat j b := fun w => d (separate w).1
  have m : seat i a ≠ seat i (!a) := by
    intro w
    have := (separate w).2
    cases a <;> contradiction
  have u := (partner (seat i a) 0).unique (y₁:=seat i (!a)) (y₂:=seat j b) ⟨m,paired _ _⟩ ⟨n,e⟩
  exact d (separate u).1

theorem color [NeZero m] (s : G.Simple) (q : V → Option (Slot t)) (p : V → ZMod m)
    (u : ∀ x y, q x = q y → p x = p y → x = y) (d : ∀ x y, G.Adj x y → q x ≠ q y)
    (S : Finset (Slot t)) (h : ∀ x y, G.Adj x y → label (q x) (q y) ∈ S) :
    G.EdgeColorable (S.card * m) := by
  let z : E → Slot t := fun e => Sym2.lift ⟨label,RoundRobin.symm⟩ ((G.ends e).map q)
  have atEdge {e : E} {x y} (a : G.ends e = s(x,y)) : z e = label (q x) (q y) := by
    unfold z
    rw [a]
    rfl
  let w (e : E) : S := ⟨z e,by
    obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    rw [atEdge a.symm]
    exact h x y ⟨e,a.symm⟩⟩
  let j : (S × ZMod m) ≃ Fin (S.card * m) := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_prod,Fintype.card_coe,ZMod.card])
  refine ⟨fun e => j (w e,G.pairSum p e),?_⟩
  rintro e f ⟨n,x,a,b⟩ r
  obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp a
  obtain ⟨z',fz⟩ := Sym2.mem_iff_exists.mp b
  obtain ⟨qeq,peq⟩ := Prod.mk.inj (j.injective r)
  have l : z e = z f := congrArg Subtype.val qeq
  rw [atEdge ey,atEdge fz] at l
  rw [sum_at p ey,sum_at p fz] at peq
  have r := (partner (q x) (label (q x) (q z'))).unique (y₁:=q y) (y₂:=q z')
    ⟨d _ _ ⟨_,ey⟩,l⟩ ⟨d _ _ ⟨_,fz⟩,rfl⟩
  exact n (s.2 (by rw [ey,fz,u _ _ r (add_left_cancel peq)]))

end RoundPairs

end Xu.UGraph
