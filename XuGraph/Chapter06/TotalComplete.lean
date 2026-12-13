import XuGraph.Chapter06.TotalColor
import XuGraph.Chapter06.EdgeValues
import XuGraph.Chapter01.GirthFour

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open RoundRobin

variable {u : V → Fin k}

theorem Simple.odd_palette (s : G.Simple) (p : V ↪ Slot m) : G.TotalColorable (2*m+1) := by
  let j := Fintype.equivFinOfCardEq (ZMod.card (2*m+1))
  refine ⟨fun x => j (p x + p x),_,?_,s.sum_coloring p j.toEmbedding,?_⟩
  · intro x y a eq
    have h := j.injective eq
    exact Loopless.ne (G := G) s.1 a (p.injective (by rw [← half (p x),h,half]))
  intro e x a eq
  obtain ⟨y,b⟩ := Sym2.mem_iff_exists.mp a
  have d := j.injective eq
  change G.pairSum p e = _ at d
  rw [sum_at p b] at d
  exact Loopless.ne (G := G) s.1 ⟨e,b⟩ (p.injective (add_left_cancel d).symm)

variable [Fintype V]

theorem Simple.total_palette (s : G.Simple) (h : G.order ≤ 2*m+1) : G.chiTotal ≤ 2*m+1 := by
  let i := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Slot m) by rwa [ZMod.card])
  exact (s.odd_palette i.some).bound

theorem Simple.total_order (s : G.Simple) : G.chiTotal ≤ G.order+1 :=
  (s.total_palette (m:=G.order/2) (by omega)).trans (by omega)

theorem Simple.odd_total_order (s : G.Simple) (o : Odd G.order) : G.chiTotal ≤ G.order := by
  obtain ⟨i,h⟩ := o
  exact (s.total_palette h.le).trans h.ge

variable [Fintype E] [DecidableEq V]

theorem TotalColoring.class_parity (p : G.TotalColoring k u c) (d : ∀ v, G.degree v + 1 = k)
    (i : Fin k) : G.order = (colorClass u i).ncard + 2 * (colorClass c i).ncard := by
  have a : G.matchedPoints (colorClass c i) = (colorClass u i)ᶜ := by
    ext x
    constructor
    · rintro ⟨e,b,t⟩ (h : u x = i)
      exact p.apart t ((show c e = i from b).trans h.symm)
    intro a
    obtain ⟨e,r,h⟩ := p.full (i:=i) (d x) a
    exact ⟨e,h,r⟩
  have t := ((edge_iff_classes.mp p.edge) i).count p.vertex.loopless
  change (G.matchedPoints (colorClass c i)).ncard = 2 * (colorClass c i).ncard at t
  rw [a] at t
  rw [← t,ncard_add_ncard_compl,Nat.card_eq_fintype_card]
  rfl

theorem Complete.total_odd (s : G.Complete) (o : Odd G.order) : G.chiTotal = G.order := by
  have d := Loopless.total_lower (G:=G) s.1.1
  rw [G.regular_max (G.complete_degree s)] at d
  exact le_antisymm (s.1.odd_total_order o) (by omega)

theorem Complete.total_even (s : G.Complete) (o : Even G.order) : G.chiTotal = G.order+1 := by
  refine le_antisymm (Simple.total_order s.1) ?_
  by_contra! h
  obtain ⟨u,c,p⟩ := (Loopless.total_le (G:=G) s.1.1).mp (show G.chiTotal ≤ G.order by omega)
  obtain ⟨x⟩ := G.vertices
  have q : colorClass u (u x) = {x} := by
    ext y
    exact ⟨fun z => by_contra fun v => p.vertex y x (s.2 y x v) z, fun e => (e : y = x) ▸ rfl⟩
  have d : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  have a := p.class_parity (fun y => by rw [G.complete_degree s y];omega) (u x)
  rw [q,ncard_singleton] at a
  obtain ⟨t,b⟩ := o
  omega

theorem Complete.total_indices (s : G.Complete) (n : ℕ) :
    (G.order = 2*n → G.chiTotal = 2*n+1) ∧ (G.order = 2*n+1 → G.chiTotal = 2*n+1) := by
  constructor
  · intro h
    rw [s.total_even ⟨n,by omega⟩,h]
  exact fun h => (s.total_odd ⟨_,h⟩).trans h

end Xu.UGraph
