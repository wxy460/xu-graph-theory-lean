import XuGraph.Chapter05.IndependentValues
import XuGraph.Chapter05.BondySets
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.UGraph
open Set BondyCut
noncomputable section
variable {V E : Type*} {G : UGraph V E} {e f : E} {S T : Set V} {x y a b : V}

theorem Loopless.deleted (h : G.Loopless) (e : E) : (G.deletedEdge e).Loopless :=
  fun i => h i.val

theorem IndepOn.recover (i : (G.deletedEdge e).IndepOn S)
    (m : ∀ x ∈ S, ∀ y ∈ S, G.ends e ≠ s(x,y)) : G.IndepOn S := by
  rintro x a y b ⟨f,w⟩
  have k : f ≠ e := fun t => m _ a _ b (t ▸ w)
  exact i _ a _ b ⟨⟨f,k⟩,w⟩

theorem IndepOn.recover_at (i : (G.deletedEdge e).IndepOn S)
    (m : G.ends e = s(x,y)) (w : x ∉ S ∨ y ∉ S) : G.IndepOn S := by
  refine i.recover ?_
  intro a p b q k
  rcases Sym2.eq_iff.mp (m.symm.trans k) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w.elim (· p) (· q)
  exact w.elim (· q) (· p)

variable [Finite V]

def AlphaCritical (G : UGraph V E) [Finite V] :=
  G.Loopless ∧ ∀ e, G.independenceNumber < (G.deletedEdge e).independenceNumber

def BetaCritical (G : UGraph V E) [Finite V] :=
  G.Loopless ∧ ∀ e, (G.deletedEdge e).coverNumber < G.coverNumber

theorem beta_iff_alpha : G.BetaCritical ↔ G.AlphaCritical := by
  rw [BetaCritical,AlphaCritical]
  refine and_congr_right (fun l => forall_congr' fun e => ?_)
  have h := gallai_vertices l
  have i := gallai_vertices (l.deleted e)
  omega

theorem AlphaCritical.simple (h : G.AlphaCritical) : G.Simple := by
  refine ⟨h.1,fun e f g => by_contra fun n => ?_⟩
  obtain ⟨S,m⟩ := independent_max (h.1.deleted e)
  have r : G.IndepOn S := m.1.onSet.recover fun x i y j t =>
    m.1.onSet _ i _ j ⟨⟨f,Ne.symm n⟩,g.symm.trans t⟩
  exact (h.2 e).not_ge (m.number.trans_le (r.bound h.1))

theorem AlphaCritical.witness (h : G.AlphaCritical) (w : G.ends e = s(x,y)) :
    ∃ S, (G.deletedEdge e).MaximumIndependent S ∧ x ∈ S ∧ y ∈ S ∧
      S.ncard = G.independenceNumber + 1 := by
  obtain ⟨S,m⟩ := independent_max (h.1.deleted e)
  have k := h.2 e
  rw [m.number] at k
  have d (t : x ∉ S ∨ y ∉ S) : False := k.not_ge ((m.1.onSet.recover_at w t).bound h.1)
  have a : x ∈ S := by_contra fun n => d (.inl n)
  have i := ((m.1.onSet.mono (show S \ {x} ⊆ S from diff_subset)).recover_at w
    (.inl fun p => p.2 rfl)).bound h.1
  rw [ncard_diff_singleton_of_mem a] at i
  exact ⟨S,m,a,by_contra fun n => d (.inr n),by omega⟩

end
end Xu.UGraph
