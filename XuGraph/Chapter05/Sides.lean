import XuGraph.Chapter05.MatchedPoints
import XuGraph.Chapter01.Parts

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E}

structure Sides (G : UGraph V E) where
  X : Set V
  Y : Set V
  xne : X.Nonempty
  yne : Y.Nonempty
  apart : Disjoint X Y
  total : ∀ v, v ∈ X ∨ v ∈ Y
  cross : ∀ e, ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(x,y)

namespace Sides
variable (B : G.Sides) {x y : V} {e : E} {S : Set V}

def ofPart {p : V → Bool} (h : G.Bipartition p) : G.Sides where
  X := {v | p v = false}
  Y := {v | p v = true}
  xne := h.1 false
  yne := h.1 true
  apart := disjoint_left.mpr (by intro v a b;exact Bool.false_ne_true (a.symm.trans b))
  total v := (Bool.eq_false_or_eq_true (p v)).symm
  cross e := by
    obtain ⟨u,v,d⟩ : ∃ x y, G.ends e = s(x,y) := ⟨_,_,(G.ends e).out_eq.symm⟩
    have n := h.2 u v ⟨e,d⟩
    rcases (Bool.eq_false_or_eq_true (p u)).symm with a|a
    · exact ⟨_,a,v,(Bool.eq_false_or_eq_true (p v)).symm.resolve_left
        (fun b => n (a.trans b.symm)),d⟩
    exact ⟨v,(Bool.eq_false_or_eq_true (p v)).symm.resolve_right (fun b => n (a.trans b.symm)),
      u,a,d.trans Sym2.eq_swap⟩

def flip : G.Sides where
  X := B.Y
  Y := B.X
  xne := B.yne
  yne := B.xne
  apart := B.apart.symm
  total x := (B.total x).symm
  cross e := by
    obtain ⟨x,a,y,b,t⟩ := B.cross e
    exact ⟨_,b,_,a,t.trans Sym2.eq_swap⟩

def L (e : E) : V := (B.cross e).choose
def R (e : E) : V := (B.cross e).choose_spec.2.choose
theorem left (e : E) : B.L e ∈ B.X := (B.cross e).choose_spec.1
theorem right (e : E) : B.R e ∈ B.Y := (B.cross e).choose_spec.2.choose_spec.1
theorem ends (e : E) : G.ends e = s(B.L e,B.R e) := (B.cross e).choose_spec.2.choose_spec.2

theorem diff (a : x ∈ B.X) (b : y ∈ B.Y) : x ≠ y :=
  fun eq => disjoint_left.mp B.apart a (eq.symm ▸ b)

theorem inc (e x) : G.Inc e x ↔ x = B.L e ∨ x = B.R e := by
  rw [Inc,B.ends,Sym2.mem_iff]

theorem incL (e) : G.Inc e (B.L e) := (B.inc _ _).mpr (.inl rfl)
theorem incR (e) : G.Inc e (B.R e) := (B.inc _ _).mpr (.inr rfl)

include B in
theorem no_loops : G.Loopless := by
  intro e h
  rw [Loop,B.ends,Sym2.mk_isDiag_iff] at h
  exact B.diff (B.left e) (B.right e) h

theorem adjacent (a : x ∈ B.X) (b : G.Adj x y) : ∃ e, x = B.L e ∧ y = B.R e := by
  obtain ⟨e,r⟩ := b
  rcases Sym2.eq_iff.mp (r.symm.trans (B.ends e)) with g|g
  · exact ⟨_,g⟩
  exact (B.diff a (B.right e) g.1).elim

theorem opposite (a : x ∈ B.X) (b : G.Adj x y) : y ∈ B.Y := by
  obtain ⟨e,_,rfl⟩ := B.adjacent a b
  exact B.right e

theorem neighbors_Y (s : S ⊆ B.X) : G.neighbors S ⊆ B.Y := by
  rintro y ⟨_,x,m,g⟩
  exact B.opposite (s m) g

theorem neighbor (s : S ⊆ B.X) (a : x ∈ S) (b : G.Adj x y) : y ∈ G.neighbors S :=
  ⟨fun u => B.diff (s u) (B.opposite (s a) b) rfl,x,a,b⟩

theorem color : ∃ p, G.Bipartition p ∧ B.X = {v | p v = false} ∧ B.Y = {v | p v = true} := by
  classical
  let p (x : V) := decide (x ∈ B.Y)
  have i (v) : p v = true ↔ v ∈ B.Y := decide_eq_true_iff
  have j (v) : p v = false ↔ v ∈ B.X := by
    rw [← Bool.not_eq_true,i]
    exact ⟨fun a => (B.total v).resolve_right a,fun a b => B.diff a b rfl⟩
  refine ⟨p,⟨?_,?_⟩,Set.ext fun v => (j v).symm,Set.ext fun v => (i v).symm⟩
  · rintro (_|_)
    · exact B.xne.imp (fun v a => (j v).mpr a)
    exact B.yne.imp (fun v a => (i v).mpr a)
  intro x y d
  rcases B.total x with m|m
  · simp [(j x).mpr m,(i y).mpr (B.opposite m d)]
  simp [(i x).mpr m,(j y).mpr (B.flip.opposite m d)]

theorem iff_bipartite : Nonempty G.Sides ↔ G.Bipartite :=
  ⟨by rintro ⟨B⟩;obtain ⟨p,q,_⟩ := B.color;exact ⟨p,q⟩,by rintro ⟨p,h⟩;exact ⟨ofPart h⟩⟩

variable {M : Set E}

theorem free_iff : G.FreeEdges M ↔ InjOn B.L M ∧ InjOn B.R M := by
  constructor
  · intro h
    exact ⟨fun e a f b m => h a b (B.incL e) (m.symm ▸ B.incL f),
      fun e a f b m => h a b (B.incR e) (m.symm ▸ B.incR f)⟩
  rintro ⟨l,r⟩ e u f v x m n
  rw [B.inc] at m n
  rcases m with a|a <;> rcases n with b|b
  · exact l u v (a.symm.trans b)
  · exact (B.diff (B.left e) (B.right f) (a.symm.trans b)).elim
  · exact (B.diff (B.left f) (B.right e) (b.symm.trans a)).elim
  exact r u v (a.symm.trans b)

theorem sat_X (a : x ∈ B.X) : G.Saturated M x ↔ x ∈ B.L '' M := by
  constructor
  · rintro ⟨e,m,d⟩
    exact ⟨_,m,((B.inc _ _).mp d |>.resolve_right (B.diff a (B.right _))).symm⟩
  rintro ⟨e,m,rfl⟩
  exact ⟨e,m,B.incL e⟩

theorem sat_Y (a : x ∈ B.Y) : G.Saturated M x ↔ x ∈ B.R '' M := by
  constructor
  · rintro ⟨e,m,d⟩
    exact ⟨_,m,((B.inc _ _).mp d |>.resolve_left (B.diff (B.left _) a).symm).symm⟩
  rintro ⟨e,m,rfl⟩
  exact ⟨e,m,B.incR e⟩

end Sides
end
end Xu.UGraph
