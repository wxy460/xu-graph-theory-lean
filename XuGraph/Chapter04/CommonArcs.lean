import XuGraph.Chapter04.OppositeRoutes

namespace Xu
variable {V E : Type*} {x y : V} {k : ℕ} {R : E → V → V → Prop}

theorem Chain.one (p : Chain R x y) (m : p.Path) : EdgePaths R x y 1 :=
  ⟨[p],rfl,by simpa using (show p.edges.Nodup from m.1),by simp [m]⟩

namespace DGraph
variable (D : DGraph V E)

def AlwaysMeet (x y : V) :=
  ∀ (p : D.DirectedWalk x y) (q : D.DirectedWalk y x), p.Path → q.Path →
    ∃ a ∈ p.edges, a ∈ q.edges

def SharedArc (x y : V) :=
  ∃ a, (∀ p : D.DirectedWalk x y, p.Path → a ∈ p.edges) ∧
    ∀ q : D.DirectedWalk y x, q.Path → a ∈ q.edges

theorem not_joint (m : D.AlwaysMeet x y) : ¬ D.BothWays x y 1 := by
  rintro ⟨L,P,h,g,b,c,d⟩
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp h
  obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp g
  obtain ⟨e,a,t⟩ := m p q (c p List.mem_cons_self) (d q List.mem_cons_self)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nodup_append] at b
  exact b.2.2 e a e t rfl

variable [Fintype V] [Fintype E]

theorem path_at_one (d : x ≠ y) (p : D.DirectedWalk x y) (m : p.Path) :
    1 ≤ Chain.eta D.step x y := by
  rw [D.edge_menger d]
  exact D.packing_le_local d (p.one m)

theorem eta_upper {S : Set V} (a : x ∈ S) (b : y ∉ S) :
    Chain.eta D.step x y ≤ D.outSize S :=
  (D.eta_iff (show x ≠ y from fun e => b (e ▸ a)) _).mp le_rfl S a b

variable [DecidableEq V]

theorem balanced_return (b : D.Balanced) (d : x ≠ y) (h : Chain.EdgePaths D.step x y k) :
    Chain.EdgePaths D.step y x k := by
  have u := D.eta_le_reverse b x y
  rw [D.edge_menger d,D.edge_menger d.symm] at u
  exact (D.edge_realize d.symm).mono ((D.packing_le_local d h).trans u)

theorem balanced_meet (b : D.Balanced) (d : x ≠ y) (h : D.AlwaysMeet x y) :
    ¬ D.Reaches x y ∧ ¬ D.Reaches y x := by
  have z : ¬ 1 ≤ Chain.eta D.step x y :=
    fun l => D.not_joint h ((D.balanced_routes b d).mono l)
  rw [← D.path_iff_reach,← D.path_iff_reach]
  constructor
  · rintro ⟨p,m⟩
    exact z (D.path_at_one d p m)
  rintro ⟨q,m⟩
  exact z ((D.path_at_one d.symm q m).trans (D.eta_le_reverse b y x))

theorem balanced_shared [Nonempty E] (b : D.Balanced) (d : x ≠ y) (h : D.AlwaysMeet x y) :
    D.SharedArc x y := by
  obtain ⟨l,r⟩ := D.balanced_meet b d h
  rw [← D.path_iff_reach] at l r
  exact ⟨Classical.arbitrary E,fun p t => (l ⟨p,t⟩).elim,fun p t => (r ⟨p,t⟩).elim⟩

end DGraph
end Xu
