import XuGraph.Chapter06.PaletteRoom

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

namespace EdgeTight

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem no_pair (h : G.EdgeTight 7) (a : G.Adj x y) (b : G.Adj x z) (p : G.Adj x u)
    (d : G.degree y ≤ 4) (l : G.degree z ≤ 4) (r : G.degree u ≤ 5)
    (n : z ≠ y) (m : u ≠ y) : ¬G.Adj u z := by
  intro j
  have t := (h.tight_path (G.adj_symm j) (G.adj_symm b) a (by omega) (Loopless.ne h.simple.1 p)
    n.symm m.symm).1
  omega

theorem one_common (h : G.EdgeTight 7) (a : G.Adj x y) (b : G.Adj x z) (p : G.Adj x u)
    (d : G.degree y ≤ 4) (l : G.degree z ≤ 4) (s : G.degree u ≤ 5)
    (n : z ≠ y) (m : u ≠ y) (q : u ≠ z)
    (av : G.Adj x v) (bv : G.Adj z v) (aw : G.Adj x w) (bw : G.Adj z w) : v = w := by
  have nz := h.no_pair a b p d l s n m
  obtain ⟨e,he⟩ := a
  obtain ⟨f,hf⟩ := b
  obtain ⟨g,hg⟩ := p
  obtain ⟨c,o⟩ := h.obstacle he
  have nx := (o.loops.ne (show G.Adj x z from ⟨f,hf⟩)).symm
  have mf := separate_edge he hf nx n
  have mg := separate_edge he hg (o.loops.ne ⟨g,hg⟩).symm m
  let A := G.omittedColors (apartEdge e) c x
  let B := G.omittedColors (apartEdge e) c y
  have pal : G.FanPalette e c x y A B {y} := FanPalette.start o
  have bound : 7+1 ≤ A.card + G.degree x ∧ 7+1 ≤ B.card + G.degree y := FanPalette.first_size o
  have top := h.bounded x
  have low : 7 ≤ (A ∪ B).card + 2 := by rw [pal.card]; omega
  have start : A.Nonempty := card_pos.mp (by omega)
  have nf := pal.outside_two start low mf hf n mg hg m (by omega) (by omega) q
  have ng := pal.outside_two start low mg hg m mf hf n (by omega) (by omega) q.symm
  have diff := pal.distinct q.symm mf mg hf hg
  obtain ⟨i,ci,mi,j,cj,mj,ij⟩ :=
    FanPalette.two_missing o.loops low (by omega : G.degree z + 3 ≤ 7)
      mf (by simp [Inc,hf]) nf
  have same (v : V) (av : G.Adj x v) (bv : G.Adj z v) :
      ∃ r ∈ apartEdge e, G.ends r = s(z,v) ∧ c r = c g := by
    have vx := (o.loops.ne av).symm
    have vz := (o.loops.ne bv).symm
    have vy : v ≠ y := by rintro rfl; have := h.sum_degrees bv; omega
    have vu : v ≠ u := by rintro rfl; exact nz (G.adj_symm bv)
    obtain ⟨r,hr⟩ := bv
    obtain ⟨t,ht⟩ := av
    have mr := separate_edge he hr vx vy
    have mt := separate_edge he ht vx vy
    refine ⟨r,mr,hr,?_⟩
    by_contra ne
    have b := pal.neighbor mt ht (FanPalette.rest_two low nf ng diff
      (pal.distinct vz mt mf ht hf) (pal.distinct vu mt mg ht hg))
    have ur := FanPalette.rest_two low nf ng diff (pal.distinct vx mr mf hr
      (hf.trans (Sym2.eq_swap ..))) ne
    exact pal.pair_path start mt ht mr (hr.trans (Sym2.eq_swap ..)) nx n b ur ci mi cj mj ij
  obtain ⟨r,r₀,r₁,r₂⟩ := same v av bv
  obtain ⟨t,t₀,t₁,t₂⟩ := same w aw bw
  exact Classical.byContradiction fun neq => pal.distinct neq r₀ t₀ r₁ t₁ (r₂.trans t₂.symm)

end EdgeTight

end Xu.UGraph
