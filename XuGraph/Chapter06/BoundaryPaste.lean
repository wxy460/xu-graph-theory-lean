import XuGraph.Chapter06.BoundCut
import XuGraph.Chapter06.BoundarySwap

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

variable {S T U : Set V} {a b c d : V}

namespace SquareBoundary
variable (s : G.SquareBoundary S a b c d)
include s

theorem align (q : G.ColorBoundary S T U) {f g : V → Fin 4}
    (p : G.ProperOn T f) (k : G.ProperOn U g) (u : f a = f c) (v : g a = g c)
    (w : f b = f d ↔ g b = g d) : Aligned S f g := by
  obtain ⟨ia,ib,_,id⟩ := s.mem
  have x := p _ (q.left.sub ia) _ (q.left.sub ib) s.ab
  have y := p _ (q.left.sub id) _ (q.left.sub ia) s.da
  have j := k _ (q.right.sub ia) _ (q.right.sub ib) s.ab
  have l := k _ (q.right.sub id) _ (q.right.sub ia) s.da
  rw [s.cover]
  unfold Aligned
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro _ (rfl|rfl|rfl|rfl) _ (rfl|rfl|rfl|rfl) <;> grind

theorem paste_one (q : G.ColorBoundary S T U)
    (f : Cap.Separated G T a b c d) (g : Cap.Separated G U a b c d) : G.Colorable 4 := by
  obtain ⟨_,p,u,v⟩ := f
  obtain ⟨_,k,w,l⟩ := g
  exact q.paste p k (s.align q p k u w (iff_of_false v l))

theorem forced [Fintype V] [Fintype E] (m : G.MinimumFour)
    (q : G.ColorBoundary S T U) : Both G T a b c d := by
  by_contra n
  have i := (s.one_or_both m q.left).resolve_right n
  have j := (s.turn.one_or_both m q.left).resolve_right (by
    rintro ⟨c,p,a,b⟩
    exact n ⟨c,p,b,a⟩)
  apply m.2.2.1
  rcases s.one m q.right with h|h
  · exact s.paste_one q i h
  exact s.turn.paste_one q j h

theorem exclude [Fintype V] [Fintype E] (m : G.MinimumFour)
    (q : G.ColorBoundary S T U) : False := by
  have r : G.ColorBoundary S U T :=
    ⟨q.right,q.left,fun _ i j => q.overlap _ j i,fun _ _ a => (q.edges _ _ a).symm⟩
  obtain ⟨_,p,u,v⟩ := s.forced m q
  obtain ⟨_,k,w,l⟩ := s.forced m r
  exact m.2.2.1 (q.paste p k (s.align q p k u w (iff_of_true v l)))

end SquareBoundary

namespace ColorBoundary

variable [Fintype V] [Fintype E]

theorem link (q : G.ColorBoundary S T U) (h : G.MaximalPlanar) (n : 4 ≤ G.order)
    (cover : S = {a,b,c,d}) (gap : ¬G.Adj a c) : G.Adj a b := by
  obtain ⟨z,i,j,k⟩ := q.second_neighbor h n (x := a) (by rw [cover];simp) d
  rw [cover] at i
  rcases i with rfl|rfl|rfl|rfl
  · exact (distinct_adj h.1 k rfl).elim
  · exact k
  · exact (gap k).elim
  exact (j rfl).elim

theorem lower (q : G.ColorBoundary S T U) (m : G.MinimumFour) (h : G.MaximalPlanar) :
    5 ≤ S.ncard := by
  by_contra! p
  obtain ⟨a,i,c,j,l,e⟩ := q.missing m
  obtain ⟨b,k,d,t,v,w,r,o,u,f⟩ := q.opposite m i j l e
  have bnd : ({a,b,c,d} : Set V).ncard = 4 := by
    have nd : [a,b,c,d].Nodup := by simp;grind
    have eq : ({a,b,c,d} : Set V) = ↑[a,b,c,d].toFinset := by ext;simp
    rw [eq,ncard_coe_finset,List.toFinset_card_of_nodup nd];rfl
  have cov : S = {a,b,c,d} := by
    symm
    apply Set.eq_of_subset_of_ncard_le _ (by omega)
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  have n := (by decide : 4 ≤ 5).trans m.order
  have ab := q.link h n cov e
  have bc := q.link h n (a := b) (b := c) (c := d) (d := a)
    (by rw [cov];ext;simp only [mem_singleton_iff,mem_insert_iff];tauto) f
  have cd := q.link h n (a := c) (b := d) (c := a) (d := b)
    (by rw [cov];ext;simp only [mem_singleton_iff,mem_insert_iff];tauto) (fun g => e (G.adj_symm g))
  have da := q.link h n (a := d) (b := a) (c := b) (d := c)
    (by rw [cov];ext;simp only [mem_singleton_iff,mem_insert_iff];tauto) (fun g => f (G.adj_symm g))
  exact SquareBoundary.exclude ⟨cov,ab,bc,cd,da,l,u,e,f⟩ m q

end ColorBoundary

theorem MinimumFour.connected_five [Fintype V] [Fintype E] (m : G.MinimumFour)
    (p : G.MaximalPlanar) : G.KConnected 5 := by
  refine G.k_joined.mpr ⟨by have := m.six p;omega,?_⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    by_contra n
    obtain ⟨T,U,⟨q⟩⟩ := ColorBoundary.border n (by
      intro v i
      rw [← Finset.coe_erase]
      have s := Finset.erase_ssubset i
      exact ih _ s ((Finset.card_lt_card s).trans h))
    exact h.not_ge ((q.lower m p).trans_eq (Set.ncard_coe_finset _))

end

end Xu.UGraph
