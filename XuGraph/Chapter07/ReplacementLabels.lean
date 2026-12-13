import XuGraph.Chapter07.ReplacementLinks
import XuGraph.Chapter01.ComponentCounts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

structure Labels (G : UGraph V E) (W : Type*) where
  dest : V → W → V
  separate : ∀ x, Function.Injective (dest x)
  onto : ∀ x y, G.Adj x y ↔ ∃ i, dest x i = y

namespace Labels

variable (L : Labels G W)

theorem exists_ports (s : G.Simple) :
    ∃ P : Ports G W, ∀ x i, (next P (x,i)).1 = L.dest x i := by
  have h (x : V) (i : W) : ∃ a, G.symmetric.ends a = (x,L.dest x i) :=
    G.paired_arc.mpr ((L.onto x _).mpr ⟨i,rfl⟩)
  choose t ht using h
  have u (x : V) (i : W) : G.symmetric.tail (t x i) = x := congrArg Prod.fst (ht x i)
  have j : Function.Bijective (Function.uncurry t) := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ e
      have r := (ht x i).symm.trans ((congrArg G.symmetric.ends (show t x i = t y j from e)).trans (ht y j))
      obtain ⟨rfl,q⟩ := Prod.mk.inj r
      exact Prod.ext rfl (L.separate _ q)
    intro a
    obtain ⟨i,hi⟩ := (L.onto _ _).mp (G.paired_arc.mp
      (show G.symmetric.Arc (G.symmetric.tail a) (G.symmetric.head a) from ⟨a,rfl⟩))
    refine ⟨(G.symmetric.tail a,i),(G.symmetric_simple s).2 ?_⟩
    rw [Function.uncurry,ht,hi]
    rfl
  let e := Equiv.ofBijective _ j
  let P : Ports G W := ⟨e.symm,by
    intro a
    obtain ⟨⟨x,i⟩,rfl⟩ := e.surjective a
    rw [e.symm_apply_apply]
    exact (u x i).symm⟩
  refine ⟨P,fun x i => ?_⟩
  obtain ⟨a,b,r⟩ : ∃ a b, t x i = (a,b) := ⟨_,_,rfl⟩
  have z : P.pos (a,b) = (x,i) := by
    rw [← r]
    exact e.symm_apply_apply (x,i)
  rw [← z,reverse,P.first]
  have m := congrArg Prod.snd (ht x i)
  rw [r] at m
  cases b <;> exact m

def ports (s : G.Simple) := (L.exists_ports s).choose

theorem target (s : G.Simple) (x : V) (i : W) :
    (next (L.ports s) (x,i)).1 = L.dest x i := (L.exists_ports s).choose_spec x i

theorem next_iff (s : G.Simple) : next (L.ports s) (x,u) = (y,v) ↔
    L.dest x u = y ∧ L.dest y v = x := by
  constructor
  · intro e
    rw [← L.target s,← L.target s,← e,twice]
    exact ⟨congrArg Prod.fst e,rfl⟩
  rintro ⟨a,b⟩
  have i := (L.target s x u).trans a
  generalize q : next (L.ports s) (x,u) = p at *
  obtain ⟨z,w⟩ := p
  dsimp only at i
  subst z
  have h := congrArg (next (L.ports s)) q
  rw [twice] at h
  exact Prod.ext rfl (L.separate y (((L.target s y w).symm.trans (congrArg Prod.fst h.symm)).trans b.symm))

theorem adjacency (s : G.Simple) (H : UGraph W F) (x y : V) (i j : W) :
    (graph (L.ports s) H).Adj (x,i) (y,j) ↔
      (x = y ∧ H.Adj i j) ∨ (L.dest x i = y ∧ L.dest y j = x) := by
  rw [adj,L.next_iff]
end Labels

end Replacement

end
end Xu
