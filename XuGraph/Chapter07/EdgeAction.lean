import XuGraph.Chapter07.PointGroup
import XuGraph.Chapter07.EdgeCorrespondence

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

def Induced (G : UGraph V E) (H : UGraph W F) (p : V ≃ W) (q : E ≃ F) :=
  ∀ a, H.ends (q a) = Sym2.map p (G.ends a)

variable {p : V ≃ W} {q : E ≃ F}

theorem Induced.edge (h : G.Induced H p q) : G.EdgeIso H q :=
  fun _ _ => (Iso.line (G := G) (H := H) ⟨p,q,h⟩).map_rel_iff.symm

theorem Induced.point (h : G.Induced H p q) : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y) :=
  Iso.adj ⟨p,q,h⟩

theorem Induced.unique {r : E ≃ F} (h : G.Induced H p q) (t : H.Simple)
    (h' : G.Induced H p r) : q = r := by
  ext a
  exact t.2 ((h a).trans (h' a).symm)

theorem induces (s : G.Simple) (t : H.Simple) (h : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)) :
    ∃! q : E ≃ F, G.Induced H p q := by
  obtain ⟨e,he⟩ := lift_edges (pairMap p) s.2 t.2
    (fun z => Sym2.inductionOn z (fun x y => h x y))
  exact ⟨e,he,fun _ hr => hr.unique t he⟩

def derived (s : G.Simple) (t : H.Simple) (h : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)) : E ≃ F :=
  (induces s t h).exists.choose

theorem derived_ends (s : G.Simple) (t : H.Simple) (h : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)) :
    G.Induced H p (derived s t h) := (induces s t h).exists.choose_spec

def edgeAction (s : G.Simple) : G.pointGroup →* Equiv.Perm E where
  toFun p := derived s s (p := p.val) p.property
  map_one' := (derived_ends s s (p := 1) (fun _ _ => Iff.rfl)).unique s
    (fun e => (congrFun Sym2.map_id (G.ends e)).symm)
  map_mul' p q := by
    have i := derived_ends s s (p := p.val) p.property
    have j := derived_ends s s (p := q.val) q.property
    apply (derived_ends s s (p := (p*q).val) (p*q).property).unique s
    intro a
    exact (i _).trans (by rw [j,Sym2.map_map]; rfl)

def edgeGroup (s : G.Simple) := (edgeAction s).range

theorem edgeAction_ends (s : G.Simple) (p : G.pointGroup) :
    G.Induced G p.val (edgeAction s p) := derived_ends s s p.property

theorem edgeAction_edge (s : G.Simple) (p : G.pointGroup) :
    G.EdgeIso G (edgeAction s p) := (edgeAction_ends s p).edge

theorem edgeAction_inc (s : G.Simple) (p : G.pointGroup) (e : E) (x : V) :
    G.Inc (edgeAction s p e) (p.val x) ↔ G.Inc e x := by
  unfold Inc
  rw [edgeAction_ends s p e,Sym2.mem_map]
  simp

def Bare (G : UGraph V E) (x : V) := ∀ e, ¬G.Inc e x

def LoneEdge (G : UGraph V E) (e : E) := ∀ a, ¬G.EdgeAdj e a

def rows (G : UGraph V E) (x : V) := {e | G.Inc e x}

theorem same_rows_swap (h : G.rows x = G.rows y) :
    G.Induced G (Equiv.swap x y) 1 := by
  intro e
  have r : G.Inc e x ↔ G.Inc e y := Set.ext_iff.mp h e
  apply Sym2.ext
  intro z
  obtain ⟨w,rfl⟩ := (Equiv.swap x y).surjective z
  rw [Sym2.mem_map]
  change G.Inc e (Equiv.swap x y w) ↔ _
  simp only [Equiv.apply_eq_iff_eq,exists_eq_right]
  by_cases i : w = x
  · subst w; rw [Equiv.swap_apply_left];exact r.symm
  by_cases j : w = y
  · subst w; rw [Equiv.swap_apply_right];exact r
  rw [Equiv.swap_apply_of_ne_of_ne i j]
  rfl

theorem edgeAction_iff_rows (s : G.Simple) :
    Function.Injective (edgeAction s) ↔ Function.Injective G.rows := by
  constructor
  · intro a x y h
    let p : G.pointGroup := ⟨_,(same_rows_swap h).point⟩
    have r : p = 1 := a (((edgeAction_ends s p).unique s (same_rows_swap h)).trans (map_one _).symm)
    have t : Equiv.swap x y x = x := congrArg (fun p : G.pointGroup => p.val x) r
    exact t.symm.trans (Equiv.swap_apply_left _ _)
  intro a p q h
  ext x
  apply a
  apply Set.ext
  intro e
  obtain ⟨e,rfl⟩ := (edgeAction s p).surjective e
  exact (edgeAction_inc s p e x).trans (by rw [h];exact (edgeAction_inc s q e x).symm)

theorem rows_injective (s : G.Simple) :
    Function.Injective G.rows ↔ (∀ e, ¬G.LoneEdge e) ∧ Set.Subsingleton {x | G.Bare x} := by
  constructor
  · intro a
    constructor
    · intro e i
      obtain ⟨x,y,n,r⟩ := Whitney.endpoints s e
      apply n
      apply a
      ext f
      change G.Inc f x ↔ G.Inc f y
      by_cases u : e = f
      · subst f; simp [Inc,r]
      exact iff_of_false (fun h => i f ⟨u,x,by simp [Inc,r],h⟩)
        (fun h => i f ⟨u,y,by simp [Inc,r],h⟩)
    intro x hx y hy
    exact a (Set.ext fun e => iff_of_false (hx e) (hy e))
  rintro ⟨a,b⟩ x y h
  have r (e) : G.Inc e x ↔ G.Inc e y := Set.ext_iff.mp h e
  by_cases i : G.Bare x
  · exact b i (show G.Bare y from fun e t => i e ((r e).mpr t))
  unfold Bare at i
  push Not at i
  obtain ⟨e,u⟩ := i
  have v := (r e).mp u
  by_contra n
  apply a e
  rintro f ⟨ne,z,g,w⟩
  have t : G.Inc f x := by
    rcases G.at_most_two u v g with k|k|k
    · exact (n k).elim
    · exact k.symm ▸ w
    · exact (r f).mpr (k.symm ▸ w)
  exact ne (G.incident_unique s n u v t ((r f).mp t))

theorem point_edge_groups [Finite V] (s : G.Simple) :
    Nonempty (G.pointGroup ≃* edgeGroup s) ↔
      (∀ e, ¬G.LoneEdge e) ∧ Set.Subsingleton {x | G.Bare x} :=
  (image_isomorphic_iff (edgeAction s)).trans ((edgeAction_iff_rows s).trans (rows_injective s))

end UGraph

end
end Xu
