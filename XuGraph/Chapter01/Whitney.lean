import XuGraph.Chapter01.WhitneyFour
import XuGraph.Chapter01.Parts
import Mathlib.Tactic.FinCases

namespace Xu.UGraph
open Finset
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}
  {i : G.line ≃g H.line} [Fintype V] [Fintype W]

def Claw (G : UGraph V E) := G.order = 4 ∧ ∃ s : G.Simple, Star (G.toSimpleGraph s)

namespace Whitney.Frame
variable (p : Frame i)

omit [Fintype W] in
theorem claw (s : G.Simple) (t : H.Simple) (c : G.Connected)
    (only : ∀ e, e = p.a ∨ e = p.b ∨ e = p.c) : G.Claw := by
  classical
  have all : (univ : Finset V) = {p.x,p.y,p.z,p.w} := by
    ext a
    simpa only [mem_univ,mem_insert,mem_singleton,true_iff] using
      (show a = p.x ∨ a = p.y ∨ a = p.z ∨ a = p.w from p.all_inside c t a)
  have center (v : V) (ne : v ≠ p.x) : G.Adj p.x v := by
    rcases (p.all_inside c t v).resolve_left ne with rfl|rfl|rfl
    · exact ⟨p.a,p.ea⟩
    · exact ⟨p.b,p.eb⟩
    · exact ⟨p.c,p.ec⟩
  have every (e : E) : G.Inc e p.x := by
    unfold Inc
    rcases only e with rfl|rfl|rfl <;> simp [p.ea,p.eb,p.ec]
  let part : V → Fin 2 := fun v => if v = p.x then 0 else 1
  refine ⟨?_,s,part,⟨?_,?_⟩,?_⟩
  · rw [order,← card_univ,all]
    simp [p.xy,p.xz,p.xw,p.yz,p.yw,p.zw]
  · intro b
    fin_cases b
    · exact ⟨p.x,if_pos rfl⟩
    · exact ⟨p.y,if_neg p.xy.symm⟩
  · intro a b
    constructor
    · intro adj
      have ne := adj.ne
      obtain ⟨e,h⟩ := adj
      have m : p.x ∈ G.ends e := every e
      rw [h,Sym2.mem_iff] at m
      rcases m with rfl|rfl
      · simp [part,ne.symm]
      · simp [part,ne]
    · intro diff
      by_cases ax : a = p.x
      · subst a
        exact center b (fun e => diff (congrArg part e.symm))
      have bx : b = p.x := by_contra fun h => diff ((if_neg ax).trans (if_neg h).symm)
      subst b
      exact G.adj_symm (center a ax)
  · have eq : univ.filter (fun v => part v = 0) = {p.x} := by
      ext v
      simp [part]
    rw [partSize,eq,card_singleton]

omit [Fintype V] in
theorem triangle (t : H.Simple) (d : H.Connected)
    (only : ∀ e, e = p.a ∨ e = p.b ∨ e = p.c) : H.Triangle := by
  classical
  haveI : Nonempty F := ⟨i p.a⟩
  have all (y : W) : y = p.u ∨ y = p.v ∨ y = p.r := by
    obtain ⟨b,m⟩ := touches d y
    obtain ⟨e,rfl⟩ := i.surjective b
    unfold Inc at m
    rcases only e with rfl|rfl|rfl
    · rw [p.fa,Sym2.mem_iff] at m
      exact .inr m
    · rw [p.fb,Sym2.mem_iff] at m
      exact m.imp_right Or.inr
    · rw [p.fc,Sym2.mem_iff] at m
      exact m.imp_right Or.inl
  refine ⟨⟨t,?_⟩,?_⟩
  · have uv : H.Adj p.u p.v := ⟨_,p.fc⟩
    have ur : H.Adj p.u p.r := ⟨_,p.fb⟩
    have vr : H.Adj p.v p.r := ⟨_,p.fa⟩
    intro a b ne
    rcases all a with rfl|rfl|rfl <;> rcases all b with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | apply H.adj_symm;assumption
  · have un : (univ : Finset W) = {p.u,p.v,p.r} := by
      ext w
      simpa only [mem_univ,mem_insert,mem_singleton,true_iff] using all w
    rw [order,← card_univ,un]
    simp [p.uv,p.ur,p.vr]

include p in
theorem classify (s : G.Simple) (t : H.Simple) (c : G.Connected) (d : H.Connected) :
    G.Isomorphic H ∨ G.Claw ∧ H.Triangle := by
  by_cases only : ∀ e, e = p.a ∨ e = p.b ∨ e = p.c
  · exact .inr ⟨p.claw s t c only,p.triangle t d only⟩
  obtain ⟨e,ne⟩ := not_forall.mp only
  rcases p.all_shapes c t e with a|b|k|h|h|h
  · exact (ne (.inl a)).elim
  · exact (ne (.inr (.inl b))).elim
  · exact (ne (.inr (.inr k))).elim
  · exact .inl (p.swap_iso s t c d h)
  · obtain ⟨l,w,⟨u,v,r⟩,m⟩ := h
    exact .inl (p.rotate.swap_iso s t c d (e := e) ⟨l,w,⟨v,r,u⟩,m⟩)
  · obtain ⟨l,w,⟨u,v,r⟩,m⟩ := h
    exact .inl (p.rotate.rotate.swap_iso s t c d (e := e) ⟨l,w,⟨r,u,v⟩,m⟩)

end Whitney.Frame

open Whitney

theorem whitney_cases (s : G.Simple) (t : H.Simple) (c : G.Connected) (d : H.Connected)
    (i : G.line ≃g H.line) :
    G.Isomorphic H ∨ G.Claw ∧ H.Triangle ∨ G.Triangle ∧ H.Claw := by
  rcases subsingleton_or_nontrivial E with small|many
  · exact .inl (iso_of_small s t c d i)
  by_cases p : Preserves i
  · by_cases q : Preserves i.symm
    · exact .inl (iso_of_stars s t c d i p q)
    obtain ⟨f⟩ := frame_of_failure t i.symm q
    rcases f.classify t s d c with h|h
    · exact .inl h.symm
    exact .inr (.inr h.symm)
  obtain ⟨f⟩ := frame_of_failure s i p
  exact (f.classify s t c d).imp_right Or.inl

theorem whitney (s : G.Simple) (t : H.Simple) (c : G.Connected) (d : H.Connected)
    (avoid : ¬ (G.Claw ∧ H.Triangle ∨ G.Triangle ∧ H.Claw))
    (h : Nonempty (G.line ≃g H.line)) : G.Isomorphic H :=
  h.elim fun i => (whitney_cases s t c d i).resolve_right avoid

end Xu.UGraph
