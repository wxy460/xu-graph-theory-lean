import XuGraph.Chapter05.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Xu.RoundRobin
variable {k : ℕ}

abbrev Slot (k : ℕ) := ZMod (2*k+1)

theorem half (x : Slot k) : ((k : Slot k)+1)*(x+x) = x := by
  have a := ZMod.natCast_self (2*k+1)
  push_cast at a
  calc
    _ = ((2*k+1 : Slot k)+1)*x := by ring
    _ = _ := by rw [a,zero_add,one_mul]

def label : Option (Slot k) → Option (Slot k) → Slot k
  | none, none => 0
  | none, some i | some i, none => i
  | some i, some j => ((k : Slot k)+1)*(i+j)

theorem symm (x y : Option (Slot k)) : label x y = label y x := by
  cases x <;> cases y <;> simp [label,add_comm]

theorem twice (x y : Slot k) : label (some x) (some y) + label (some x) (some y) = x+y :=
  (mul_add _ _ _).symm.trans (half _)

theorem partner (x : Option (Slot k)) (i : Slot k) :
    ∃! y, x ≠ y ∧ label x y = i := by
  cases x with
  | none =>
    exact ⟨some i,⟨by simp,rfl⟩,by rintro (_|z) h <;> simp [label] at *;assumption⟩
  | some x =>
    by_cases t : x = i
    · subst i
      refine ⟨none,⟨by simp,rfl⟩,?_⟩
      rintro (_|y) ⟨n,h⟩
      · rfl
      have b := twice x y
      rw [h] at b
      exact False.elim (n (congrArg some (add_left_cancel b)))
    let z := i+i-x
    have e : x+z = i+i := by rw [add_comm];exact sub_add_cancel _ _
    have n : x ≠ z := by
      intro g
      rw [← g] at e
      exact t (by rw [← half x,e,half])
    refine ⟨some z,⟨fun r => n (Option.some.inj r),by rw [label,e,half]⟩,?_⟩
    rintro (_|y) ⟨_,h⟩
    · exact False.elim (t h)
    have b := twice x y
    rw [h] at b
    exact congrArg some (add_left_cancel (b.symm.trans e.symm))

variable {V E : Type*} {G : UGraph V E}

def color (u : V ≃ Option (Slot k)) (G : UGraph V E) (e : E) : Slot k :=
  Sym2.lift ⟨label, symm⟩ ((G.ends e).map u)

theorem color_ends (u : V ≃ Option (Slot k)) {x y : V} {e : E} (h : G.ends e = s(x,y)) :
    color u G e = label (u x) (u y) := by
  rw [color,h]
  rfl

theorem resolution (g : G.Complete) (u : V ≃ Option (Slot k)) :
    G.Resolution (color u G) := by
  apply (UGraph.resolution_at g.1.1).mpr
  intro i x
  obtain ⟨z,⟨a,b⟩,uniq⟩ := partner (u x) i
  obtain ⟨y,rfl⟩ := u.surjective z
  obtain ⟨e,m⟩ := g.2 x y (fun h => a (congrArg u h))
  refine ⟨e,⟨(color_ends u m).trans b,Sym2.mem_iff_exists.mpr ⟨_,m⟩⟩,?_⟩
  rintro f ⟨h,r⟩
  obtain ⟨v,q⟩ := Sym2.mem_iff_exists.mp r
  have ne : u x ≠ u v := by
    intro l
    apply g.1.1 f
    rw [UGraph.Loop,q,Sym2.mk_isDiag_iff]
    exact u.injective l
  have t := u.injective (uniq (u v) ⟨ne,(color_ends u q).symm.trans h⟩)
  exact g.1.2 (by rw [m,q,t])

theorem complete [Fintype V] {n : ℕ} (g : G.Complete) (p : 0 < n)
    (m : G.order = 2*n) : ∃ f : E → ZMod (2*n-1), G.Resolution f := by
  obtain _|k := n
  · omega
  rw [show 2*(k+1)-1 = 2*k+1 by omega]
  have h : Fintype.card V = Fintype.card (Option (Slot k)) := by
    rw [Fintype.card_option,ZMod.card,← show G.order = Fintype.card V from rfl,m]
    omega
  exact ⟨_,resolution g (Fintype.equivOfCardEq h)⟩

theorem biclique {X Y : Type*} [Nonempty X] [Nonempty Y] {n : ℕ}
    (l : X ≃ ZMod n) (r : Y ≃ ZMod n) :
    (UGraph.completeBipartite X Y).Resolution (fun e => l e.1 + r e.2) := by
  apply (UGraph.resolution_at (by
    rintro ⟨x,y⟩
    simp [UGraph.Loop,UGraph.completeBipartite])).mpr
  intro i v
  cases v with
  | inl x =>
    refine ⟨(x,r.symm (i-l x)),⟨?_,by simp [UGraph.Inc,UGraph.completeBipartite]⟩,?_⟩
    · simp
    rintro ⟨u,v⟩ ⟨e,h⟩
    simp [UGraph.Inc,UGraph.completeBipartite] at h
    subst u
    exact Prod.ext rfl (r.eq_symm_apply.mpr (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)))
  | inr y =>
    refine ⟨(l.symm (i-r y),y),⟨?_,by simp [UGraph.Inc,UGraph.completeBipartite]⟩,?_⟩
    · simp
    rintro ⟨u,v⟩ ⟨e,h⟩
    simp [UGraph.Inc,UGraph.completeBipartite] at h
    subst v
    exact Prod.ext (l.eq_symm_apply.mpr (eq_sub_iff_add_eq.mpr e)) rfl

theorem complete_factorable [Fintype V] [DecidableEq V] [Fintype E] {n : ℕ}
    (g : G.Complete) (p : 0 < n) (m : G.order = 2*n) : G.Factorable 1 := by
  haveI : NeZero (2*n-1) := ⟨by omega⟩
  obtain ⟨f,h⟩ := complete g p m
  exact h.factorable

theorem biclique_factorable {X Y : Type*} [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (h : Fintype.card X = Fintype.card Y) :
    (UGraph.completeBipartite X Y).Factorable 1 := by
  let n := Fintype.card X
  haveI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let l : X ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  let r : Y ≃ ZMod n := Fintype.equivOfCardEq (h.symm.trans (ZMod.card n).symm)
  exact (biclique l r).factorable

end Xu.RoundRobin

namespace Xu.Figure56
open RoundRobin

def v (i : Fin 6) : Option (Slot 2) :=
  if i.val = 5 then none else some i.val

def edges := ((List.finRange 6).flatMap fun i =>
  ((List.finRange 6).filter (i < ·)).map fun j => (i,j))

def colors := edges.map fun p => (label (v p.1) (v p.2)).val

theorem indices : Function.Bijective v := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by unfold Function.Injective;decide +kernel,by
    rw [Fintype.card_option,ZMod.card,Fintype.card_fin]⟩

theorem rounds : colors = [3,1,4,2,0,4,2,0,1,0,3,2,1,3,4] := by decide +kernel

end Xu.Figure56
