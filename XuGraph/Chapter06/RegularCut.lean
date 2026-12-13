import XuGraph.Chapter06.Vizing
import XuGraph.Chapter06.EdgeRegular
import XuGraph.Chapter05.TreeMatching
import XuGraph.Chapter05.TutteInduction

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

section
variable [Finite V]

theorem Joined.no_cut {C : Set V} (h : G.Joined C) (n : C.Nonempty) (b : x ∉ C)
    (cov : ∀ y, G.Adj x y → y ∈ C) : G.ConnectedVertex x := by
  obtain ⟨w,t⟩ := n
  have o : ∀ v ∈ C, v ≠ x := fun _ i e => b (e ▸ i)
  let q : V → Quotient (G.withoutVertex x) := fun v =>
    if d : v = x then Quotient.mk _ ⟨w,o _ t⟩ else Quotient.mk _ ⟨v,d⟩
  have step : ∀ u, u ≠ x → ∀ v, v ≠ x → G.Adj u v → q u = q v := by
    intro u i v j e
    simp only [q,dif_neg i,dif_neg j]
    apply Quotient.sound
    exact Relation.ReflTransGen.single e
  have root : ∀ y, G.Adj x y → q x = q y := by
    intro y a
    exact h (fun v => q x = q v) (fun u i v j e => by dsimp only; rw [step _ (o _ i) _ (o _ j) e])
      _ t _ (cov _ a) (by simp [q,o w t])
  have adj : ∀ u v, G.Adj u v → q u = q v := by
    intro u v a
    by_cases i : u = x
    · exact i.symm ▸ root v (i ▸ a)
    by_cases j : v = x
    · subst v
      exact (root u (G.adj_symm a)).symm
    exact step _ i _ j a
  let Q : Quotient G.related → Quotient (G.withoutVertex x) :=
    Quotient.lift q (by
      intro u v p
      change Relation.ReflTransGen G.Adj u v at p
      induction p with
      | refl => rfl
      | tail _ a ih => exact ih.trans (adj _ _ a))
  have onto : Function.Surjective Q := by
    intro z
    refine Quotient.inductionOn z fun v => ⟨Quotient.mk _ v.val,?_⟩
    change q v.val = _
    simp [q,v.property]
  exact not_lt_of_ge (Nat.card_le_card_of_surjective Q onto)

theorem Resolution.no_cut {I : Type*} [Nonempty I] {f : E → I}
    (h : G.Resolution f) (x : V) : G.ConnectedVertex x := by
  have a := (h (Classical.arbitrary I)).single_odd x
  rw [G.odd_count_eq] at a
  obtain ⟨C,u⟩ := Set.nonempty_of_ncard_ne_zero (show (G.oddParts {x}).ncard ≠ 0 by omega)
  apply u.1.linked.no_cut u.1.ne (fun v => u.1.outside x v rfl)
  rintro y ⟨e,p⟩
  obtain ⟨g,mg,r,ir,t,nt,b⟩ := (h (f e)).crosses_odd u.2
  obtain rfl : t = x := by
    by_contra d
    exact nt (u.1.closed _ ir _ d ⟨g,b⟩)
  obtain rfl : e = g := (h (f e)).1.free (e:=e) rfl mg (x:=t)
    (by simp [Inc,p]) (by simp [Inc,b])
  have w := Sym2.eq_iff.mp (p.symm.trans b)
  rcases w with ⟨j,k⟩|⟨_,k⟩
  · exact (k.trans j).symm ▸ ir
  exact k.symm ▸ ir

theorem CutVertex.adjacent (p : G.CutVertex x) : ∃ y, G.Adj x y := by
  by_contra! bad
  have a : 0 < Nat.card (Quotient (G.withoutVertex x)) := Nat.lt_of_le_of_lt (Nat.zero_le _) p
  obtain ⟨q⟩ := (Nat.card_pos_iff.mp a).1
  obtain ⟨w,_⟩ := Quotient.exists_rep q
  have s : G.Joined {w.val} := by
    rintro _ _ i (rfl : i = w.val) j (rfl : j = w.val) z
    exact z
  exact s.no_cut (singleton_nonempty _) (Ne.symm w.property) (fun _ h => (bad _ h).elim) p

end

section

variable [Fintype E] [DecidableEq V] [Fintype V]

theorem Simple.match_bound (s : G.Simple) (h : G.maxDegree * G.matchNumber < G.size) :
    G.ClassTwo := by
  apply (Simple.classify s).resolve_left
  intro a
  obtain ⟨_,p⟩ := chiEdge_le.mp a.2.le
  exact h.not_ge (EdgeColoring.packed p s.1)

theorem Simple.half_bound (s : G.Simple) (h : G.maxDegree * (G.order/2) < G.size) :
    G.ClassTwo := by
  apply (Simple.classify s).resolve_left
  intro a
  obtain ⟨_,p⟩ := chiEdge_le.mp a.2.le
  exact h.not_ge (EdgeColoring.volume p s.1)

theorem Simple.odd_bound (s : G.Simple) (n : G.order = 2*k+1) (h : k*G.maxDegree < G.size) :
    G.ClassTwo := Simple.half_bound s (by rwa [show G.order/2 = k by omega,mul_comm])

theorem Regular.odd_second (r : G.Regular k) (s : G.Simple) (d : 0 < k) (n : Odd G.order) :
    G.ClassTwo := by
  refine (Simple.classify s).resolve_left fun a => ?_
  exact (r.odd_edges s.1 d n).ne ((G.regular_max r).symm.trans a.2.symm)

theorem Regular.odd_nonempty [Nonempty E] (r : G.Regular k) (s : G.Simple) (n : Odd G.order) :
    G.ClassTwo := by
  have e : 0 < G.size := Fintype.card_pos
  have d := G.regular_count r
  exact r.odd_second s (Nat.pos_of_ne_zero fun h => by rw [h] at d; simp at d; omega) n

theorem Regular.cut_second (r : G.Regular k) (s : G.Simple) (b : G.CutVertex x) :
    G.ClassTwo := by
  apply (Simple.classify s).resolve_left
  intro a
  obtain ⟨d,h⟩ := chiEdge_le.mp (a.2.trans (G.regular_max r)).le
  obtain ⟨_,e,_⟩ := b.adjacent
  letI : Nonempty (Fin k) := ⟨d e⟩
  exact (EdgeColoring.resolution h s.1 r).no_cut x b

end

end Xu.UGraph
