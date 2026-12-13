import XuGraph.Chapter06.MinimumFour

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

namespace MinimumFour

def Failure (n : ℕ) := ∃ (X A : Type) (_ : Fintype X) (_ : Fintype A)
  (K : UGraph X A), K.order = n ∧ K.Simple ∧ K.Planar ∧ ¬ K.Colorable 4

theorem failure : (∃ n, Failure n) ↔ ¬Tait.FourPoints := by
  constructor
  · rintro ⟨_,X,A,h,k,K,_,s,p,q⟩ t
    exact q (@t X A h k K p s.1)
  intro e
  by_contra d
  apply e
  intro X A _ _ K p l
  letI := Fintype.ofFinite {z : Sym2 X // z ∈ range K.ends ∧ ¬z.IsDiag}
  have t : K.simpleCore.Colorable 4 := by
    by_contra q
    exact d ⟨_,_,_,inferInstance,inferInstance,K.simpleCore,rfl,K.simpleCore_simple,
      K.simpleCore_minor.planar p,q⟩
  exact t.pull id fun x y a => (K.simpleCore_adj x y).mpr ⟨a,l.ne a⟩

theorem exists_minimal : ¬Tait.FourPoints ↔
    ∃ (X A : Type) (_ : Fintype X) (_ : Fintype A) (K : UGraph X A),
      K.MinimumFour ∧ K.MaximalPlanar := by
  constructor
  · intro p
    have f := failure.mpr p
    obtain ⟨X,A,u,v,K,r,s,m,q⟩ := Nat.find_spec f
    letI := u
    letI := v
    have h : K.MinimumFour := by
      refine ⟨s,m,q,?_⟩
      intro Y B _ _ L b c g
      by_contra j
      exact Nat.find_min f (b.trans_eq r) ⟨Y,B,inferInstance,inferInstance,L,rfl,c,g,j⟩
    obtain ⟨B,b,L,t,a,_⟩ := h.triangulates
    exact ⟨X,B,u,b,L,t,a⟩
  rintro ⟨X,A,u,v,K,h,_⟩ t
  exact h.2.2.1 (@t X A u v K h.2.1 h.1.1)

theorem five_at_every_vertex [Fintype V] [Fintype E] (h : G.MinimumFour) (m : G.MaximalPlanar)
    (v : V) : 5 ≤ G.degree v := by
  by_contra! b
  obtain ⟨l,k⟩ := Fary.get_belt m ((by decide : 4 ≤ 5).trans h.order) v
  have w := h.four_neighbors v
  exact h.no_Q ((DiskPattern.round_iff h.1).mpr
    ⟨v,DiskPattern.ring_of_belt k (by rw [k.size h.1];omega)⟩)

theorem six [Fintype V] [Fintype E] (h : G.MinimumFour) (m : G.MaximalPlanar) :
    6 ≤ G.order := by
  letI := G.vertices
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨l,b⟩ := Fary.get_belt m ((by decide : 4 ≤ 5).trans h.order) v
  have d : (v :: l).Nodup := List.nodup_cons.mpr
    ⟨fun i => distinct_adj h.1 ((b.mem v).mp i) rfl,b.nd⟩
  have t := d.length_le_card
  rw [List.length_cons,b.size m.1] at t
  exact (Nat.succ_le_succ (h.five_at_every_vertex m v)).trans t

end MinimumFour

namespace DiskPattern

theorem O_reducible : O.Reducible := fun _ h => no_O h.1
theorem P_reducible : (round 0).Reducible := fun _ h => h.no_P
theorem Q_reducible : (round 1).Reducible := fun _ h => h.no_Q

theorem criterion {S : Finset DiskPattern} (u : Unavoidable S 4)
    (h : ∀ C ∈ S, C.Reducible) : Tait.FourPoints := by
  by_contra p
  obtain ⟨X,A,t,w,K,m,b⟩ := MinimumFour.exists_minimal.mp p
  letI := t
  letI := w
  obtain ⟨C,j,q⟩ := u K ((by decide : 4 ≤ 5).trans m.order) b
  exact h C j K m q

theorem last_iff : (round 2).Reducible ↔ Tait.FourPoints := by
  constructor
  · intro h
    apply criterion unavoidable
    intro C k
    simp only [collection,Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|rfl|rfl|rfl
    · exact O_reducible
    · exact P_reducible
    · exact Q_reducible
    exact h
  intro h X A _ _ K m _
  exact m.2.2.1 (h K m.2.1 m.1.1)

end DiskPattern

end

end Xu.UGraph
