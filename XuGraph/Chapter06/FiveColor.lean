import XuGraph.Chapter06.KempeCrossing
import XuGraph.Chapter03.Triangulation

namespace Xu.UGraph
open Set
open scoped Classical
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E}

theorem five_neighbors {l : List V} (h : l.length = 5) :
    ∃ a b c d e, l = [a,b,c,d,e] := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a,b,c,d,e,by rw [h]⟩

theorem MaximalPlanar.extend_five [Fintype V] [Fintype E]
    (h : G.MaximalPlanar) (n : 4 ≤ G.order) (r : V) (low : G.degree r ≤ 5)
    (p : G.Paintable 5 {r}ᶜ) : G.Colorable 5 := by
  have t : (G.lastSet r).card ≤ 5 := (G.lastSet_card h.1 r).trans_le low
  by_contra u
  obtain ⟨f,g⟩ := p
  obtain ⟨l,b⟩ := Fary.get_belt h n r
  have len : l.length = 5 := by
    rw [b.size h.1,← G.lastSet_card h.1,(g.injective_neighbors h.1.1 t u).2]
  obtain ⟨a,x,c,d,e,rfl⟩ := five_neighbors len
  exact u (belt_five h.1 h.2.1 b ⟨f,g⟩ t)

theorem planar_five_induction (n : ℕ) :
    ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V] [Fintype E],
      G.order < n → G.Simple → G.Planar → G.Colorable 5 := by
  induction n with
  | zero => intro _ _ _ _ _ h;exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E G _ _ b s p
    by_cases small : G.order ≤ 5
    · exact (Loopless.order_colorable (G := G) s.1).mono small
    obtain ⟨_,F,H,w,m,j,u⟩ := (triangulates_iff s p).mpr (by omega)
    letI := Fintype.ofFinite F
    letI := H.vertices
    have big : 6 ≤ H.order := Nat.lt_of_not_ge small
    obtain ⟨r,_,l⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H.degree
    have low : H.degree r ≤ 5 := l.symm.trans_le (m.2.1.min_degree m.1)
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide : 1 < 6) big)
    obtain ⟨q,o⟩ := exists_ne r
    have a : ({r}ᶜ : Set V).Nonempty := ⟨q,o⟩
    let J := Subgraph.induced H.Inc _ a
    have lt : (H.restrict J).order < G.order := Fintype.card_subtype_lt
      (p := (· ∈ J.verts)) (x := r) (fun h => h rfl)
    have t := ih (H.restrict J) (by omega) (restrict_simple m.1 J) (m.2.1.restrict J)
    have k := m.extend_five ((show 4 ≤ 6 by decide).trans big) r low ((paintable_iff a).mpr t)
    exact k.pull id fun _ _ ⟨e,d⟩ => ⟨j e,(u e).trans d⟩

theorem Planar.five_color [Fintype V] [Finite E] (p : G.Planar) (l : G.Loopless) :
    G.Colorable 5 := by
  letI := Fintype.ofFinite {z : Sym2 V // z ∈ range G.ends ∧ ¬z.IsDiag}
  have t := planar_five_induction (G.simpleCore.order+1) G.simpleCore (Nat.lt_succ_self _)
    G.simpleCore_simple (G.simpleCore_minor.planar p)
  exact t.pull id fun x y h => (G.simpleCore_adj x y).mpr ⟨h,l.ne h⟩

theorem Planar.chi_le_five [Finite V] [Finite E] (p : G.Planar) (l : G.Loopless) :
    G.chi ≤ 5 := by
  letI := Fintype.ofFinite V
  exact l.chi_le.mpr (p.five_color l)

end Xu.UGraph
