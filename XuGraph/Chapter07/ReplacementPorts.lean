import XuGraph.Chapter04.SmallConnectivity

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

structure Ports (G : UGraph V E) (W : Type*) where
  pos : E × Bool ≃ V × W
  first : ∀ a, (pos a).1 = G.symmetric.tail a

def graph (P : Ports G W) (H : UGraph W F) : UGraph (V × W) (E ⊕ V × F) where
  vertices := ⟨G.vertices.some,H.vertices.some⟩
  ends
    | .inl e => s(P.pos (e,false),P.pos (e,true))
    | .inr (x,f) => (H.ends f).map (Prod.mk x)

variable (P : Ports G W) {p q : V × W} {f : F}

def next (p : V × W) : V × W :=
  let t := P.pos.symm p
  P.pos (t.1,!t.2)

theorem reverse (e : E) (b : Bool) : next P (P.pos (e,b)) = P.pos (e,!b) := by
  simp [next]

theorem twice : Function.Involutive (next P) := by
  intro p
  obtain ⟨⟨a,b⟩,rfl⟩ := P.pos.surjective p
  rw [reverse,reverse,Bool.not_not]

theorem changes (p : V × W) : next P p ≠ p := by
  obtain ⟨⟨a,b⟩,rfl⟩ := P.pos.surjective p
  rw [reverse,P.pos.injective.ne_iff]
  cases b <;> simp

theorem original (e : E) (b : Bool) :
    G.ends e = s((P.pos (e,b)).1,(P.pos (e,!b)).1) := by
  rw [P.first,P.first]
  cases b
  · exact (G.ends e).out_eq.symm
  · exact (G.ends e).out_eq.symm.trans (Sym2.eq_swap ..)

theorem other_side (P : Ports G W) (e : E) :
    G.ends e = s(x,y) ↔ ∃ b, (P.pos (e,b)).1 = x ∧ (P.pos (e,!b)).1 = y := by
  constructor
  · rw [original P e false,Sym2.eq_iff]
    rintro (⟨l,r⟩|⟨l,r⟩)
    · exact ⟨false,l,r⟩
    · exact ⟨true,r,l⟩
  rintro ⟨b,rfl,rfl⟩
  exact original P e b

theorem projected (p : V × W) : G.ends (P.pos.symm p).1 = s(p.1,(next P p).1) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := P.pos.surjective p
  rw [P.pos.symm_apply_apply,reverse]
  exact original P a b

theorem external (s : ∀ e, ¬G.Loop e) (p : V × W) : p.1 ≠ (next P p).1 := by
  intro h
  apply s (P.pos.symm p).1
  rw [UGraph.Loop,projected P p,h]
  rfl

theorem across (H : UGraph W F) :
    (graph P H).ends (.inl e) = s(p,q) ↔ ∃ b, P.pos (e,b) = p ∧ P.pos (e,!b) = q := by
  change s(_,_) = _ ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩)
    · exact ⟨false,l,r⟩
    · exact ⟨true,r,l⟩
  rintro ⟨b,rfl,rfl⟩
  cases b
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem internal (H : UGraph W F) :
    (graph P H).ends (.inr (x,f)) = s(p,q) ↔
      p.1 = x ∧ q.1 = x ∧ H.ends f = s(p.2,q.2) := by
  change (H.ends f).map (Prod.mk x) = _ ↔ _
  induction H.ends f using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    simp only [Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq]
    grind

theorem adj (H : UGraph W F) (p q : V × W) :
    (graph P H).Adj p q ↔ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ next P p = q := by
  constructor
  · rintro ⟨e|⟨x,f⟩,h⟩
    · obtain ⟨b,rfl,rfl⟩ := (across P H).mp h
      exact .inr (reverse P e b)
    obtain ⟨r,t,h⟩ := (internal P H).mp h
    exact .inl ⟨r.trans t.symm,f,h⟩
  rintro (⟨r,f,h⟩|rfl)
  · exact ⟨.inr (p.1,f),(internal P H).mpr ⟨rfl,r.symm,h⟩⟩
  obtain ⟨⟨e,b⟩,rfl⟩ := P.pos.surjective p
  exact ⟨.inl e,(across P H).mpr ⟨b,rfl,(reverse P e b).symm⟩⟩

end Replacement

end
end Xu
