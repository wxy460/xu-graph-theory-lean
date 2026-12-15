import XuGraph.Chapter01.MooreHalves

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V] {f : V → Bool} {t u v : V} (s : Halves G f)
include s

theorem Halves.either (a : y ∈ inside G f x) (b : z ∈ inside G f x)
    (ne : y ≠ z) (c : t ∈ inside G f x) : t = y ∨ t = z := by
  have e : {y,z} = inside G f x :=
    eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b)) (by rw [s.two,card_pair ne])
  rw [← e,mem_insert,mem_singleton] at c
  exact c

theorem Halves.next (x y : V) : ∃ z, z ∈ inside G f x ∧ z ≠ y :=
  exists_mem_ne (by rw [s.two];decide) _

theorem Halves.block (ab : G.Adj a b) (bz : G.Adj b z) (zc : G.Adj z c)
    (fa : f a ≠ f z) (fb : f b = f a) (fc : f c = f z) : ¬ G.Adj a c := by
  intro ac
  have e := s.square (show a ≠ z by grind) ab (G.adj_symm bz) ac zc
  grind

theorem Halves.force_other (ab : G.Adj a b) (ac : G.Adj a c) (bc : b ≠ c)
    (bz : G.Adj b z) (zu : G.Adj z u) (uv : G.Adj u v) (vz : v ≠ z)
    (fa : f a ≠ f z) (fb : f b = f a) (fc : f c = f a)
    (fu : f u = f z) (fv : f v = f z) (cu : ¬G.Adj c u) : G.Adj a v := by
  obtain ⟨w,aw,uw⟩ := s.via (show a ≠ u by grind) (s.block ab bz zu fa fb fu)
  have wn : f w ≠ f a := by
    intro e
    have wb := s.either (in_inside.mpr ⟨ab,fb⟩) (in_inside.mpr ⟨ac,fc⟩) bc (in_inside.mpr ⟨aw,e⟩)
    rcases wb with rfl|rfl
    · exact s.triangle bz (G.adj_symm uw) zu
    exact cu (G.adj_symm uw)
  have fw : f w = f u := by
    rw [fu]
    cases a' : f a <;> cases w' : f w <;> cases z' : f z <;> grind
  have wv := s.either (in_inside.mpr ⟨uv,fv.trans fu.symm⟩)
    (in_inside.mpr ⟨G.adj_symm zu,fu.symm⟩) vz (in_inside.mpr ⟨uw,fw⟩)
  rcases wv with rfl|rfl
  · exact aw
  exact (s.triangle ab aw bz).elim

theorem Halves.stay (ab : G.Adj a b) (bc : G.Adj b c) (cx : G.Adj c x)
    (ac : a ≠ c) (bx : b ≠ x) (az : G.Adj a z) (xz : G.Adj x z)
    (fb : f b = f a) (fc : f c = f a) (fx : f x = f a) : f z = f a := by
  by_contra n
  obtain ⟨u,hu,_⟩ := s.next z z
  obtain ⟨v,hv,vz⟩ := s.next u z
  obtain ⟨zu,fu⟩ := in_inside.mp hu
  obtain ⟨uv,fv⟩ := in_inside.mp hv
  have bu := s.block (G.adj_symm ab) az zu (by grind) fb.symm fu
  have cu := s.block cx xz zu (by grind) (by grind) fu
  have bv := s.force_other (G.adj_symm ab) bc ac az zu uv vz (by grind)
    fb.symm (by grind) fu (fv.trans fu) cu
  have cv := s.force_other cx (G.adj_symm bc) bx.symm xz zu uv vz (by grind)
    (by grind) (by grind) fu (fv.trans fu) bu
  exact s.triangle bc bv cv

theorem Halves.through (x : V) :
    ∃ p : Pentagon G, p.Has x ∧ ∀ i, f (p.atV i) = f x := by
  obtain ⟨b,hb,_⟩ := s.next x x
  obtain ⟨c,hc,cx⟩ := s.next b x
  obtain ⟨a,ha,ab⟩ := s.next c b
  obtain ⟨xb,fb⟩ := in_inside.mp hb
  obtain ⟨bc,fc⟩ := in_inside.mp hc
  obtain ⟨ca,fa⟩ := in_inside.mp ha
  obtain ⟨z,xz,az⟩ := s.close xb bc ca cx.symm ab.symm
  have fz := s.stay xb bc ca cx.symm ab.symm xz az fb (fc.trans fb) (fa.trans (fc.trans fb))
  let p : Pentagon G := ⟨![x,b,c,a,z],by
    intro i
    fin_cases i
    · exact xb
    · exact bc
    · exact ca
    · exact az
    exact G.adj_symm xz⟩
  refine ⟨p,⟨0,rfl⟩,?_⟩
  intro i
  fin_cases i
  · rfl
  · exact fb
  · exact fc.trans fb
  · exact fa.trans (fc.trans fb)
  exact fz

end MooreUnique

end
end Xu
