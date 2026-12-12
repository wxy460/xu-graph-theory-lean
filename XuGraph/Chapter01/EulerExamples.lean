import XuGraph.Chapter01.EulerNetworks
import XuGraph.Chapter01.CubeCycles
import XuGraph.Chapter01.Rotation

namespace Xu.UGraph
open Finset SimpleGraph
variable {V E W : Type*} {k : ℕ}

theorem regular_euler_iff [Fintype E] [DecidableEq V] (G : UGraph V E)
    (con : G.Connected) (r : G.Regular k) : G.Eulerian ↔ Even k := by
  obtain ⟨x⟩ := G.vertices
  rw [G.euler_iff,and_iff_right con]
  exact ⟨fun h => r x ▸ h x,fun h y => (r y).symm ▸ h⟩

theorem complete_euler_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : UGraph V E) (h : G.Complete) : G.Eulerian ↔ Odd G.order := by
  have c : G.Connected := by
    intro x y
    by_cases eq : x = y
    · subst y;exact .refl
    exact .single (h.2 _ _ eq)
  have pos : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  rw [G.regular_euler_iff c (G.complete_degree h),Nat.even_iff,Nat.odd_iff]
  omega

theorem asGraph_connected [Nonempty V] (H : SimpleGraph V) :
    (asGraph H).Connected ↔ H.Connected := by
  constructor
  · intro c
    constructor
    intro x y
    apply (reachable_iff_reflTransGen _ _).mpr
    exact Relation.ReflTransGen.mono (fun a b => (asGraph_adj H a b).mp) (c x y)
  intro c x y
  exact Relation.ReflTransGen.mono (fun a b => (asGraph_adj H a b).mpr)
    ((reachable_iff_reflTransGen _ _).mp (c x y))

section
variable [Nonempty V] [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem asGraph_degree (v : V) : (asGraph H).degree v = H.degree v := by
  classical
  rw [← (asGraph H).lastSet_card (asGraph_simple H),← card_neighborFinset_eq_degree]
  congr 1
  ext u
  rw [lastSet,mem_filter,mem_neighborFinset,asGraph_adj]
  simp

theorem asGraph_euler_iff : (asGraph H).Eulerian ↔ H.Connected ∧ ∀ v, Even (H.degree v) := by
  rw [euler_iff,asGraph_connected]
  simp only [EvenGraph,asGraph_degree]

theorem asGraph_trail_iff : Chain.HasEulerTrail (asGraph H).step ↔
    H.Connected ∧ #{v | Odd (H.degree v)} ≤ 2 := by
  rw [euler_trail_iff,asGraph_connected]
  simp only [oddVertices,asGraph_degree]

end

theorem cube_euler_iff (n : ℕ) : (Cube.graph n).Eulerian ↔ Even n := by
  have c : (cube n).Connected := connected_iff_ediam_ne_top.mpr
    (by rw [cube_diameter];exact ENat.coe_ne_top _)
  rw [Cube.graph,asGraph_euler_iff,and_iff_right c]
  simp only [(cube_regular n).degree_eq,forall_const]

theorem completeBipartite_connected (V W : Type*) [Nonempty V] [Nonempty W] :
    (completeBipartite V W).Connected := by
  let A := completeBipartite V W
  have across (v : V) (w : W) : A.Adj (.inl v) (.inr w) := ⟨(v,w),rfl⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty V)
  obtain ⟨b⟩ := (inferInstance : Nonempty W)
  rintro (v|w) (u|t)
  · exact .tail (.single (across v b)) (A.adj_symm (across u b))
  · exact .single (across v t)
  · exact .single (A.adj_symm (across u w))
  exact .tail (.single (A.adj_symm (across a w))) (across a t)

section
variable (V W : Type*) [Nonempty V] [Nonempty W] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

theorem left_degree (v : V) : (completeBipartite V W).degree (.inl v) = Fintype.card W := by
  rw [degree,Fintype.sum_prod_type]
  simp [completeBipartite,multiplicity,-sum_boole]

theorem right_degree (w : W) : (completeBipartite V W).degree (.inr w) = Fintype.card V := by
  rw [degree,Fintype.sum_prod_type]
  simp [completeBipartite,multiplicity,-sum_boole]

theorem completeBipartite_euler : (completeBipartite V W).Eulerian ↔
    Even (Fintype.card V) ∧ Even (Fintype.card W) := by
  rw [euler_iff,and_iff_right (completeBipartite_connected V W)]
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  constructor
  · intro h
    exact ⟨right_degree V W w ▸ h (.inr w),left_degree V W v ▸ h (.inl v)⟩
  rintro ⟨l,r⟩ (a|b)
  · rwa [left_degree]
  rwa [right_degree]

theorem two_by_open : (∃ x y, x ≠ y ∧ Chain.EulerFrom (completeBipartite (Fin 2) W).step x y) ↔
    Odd (Fintype.card W) := by
  let G := completeBipartite (Fin 2) W
  rw [euler_open_iff,and_iff_right (completeBipartite_connected _ _)]
  constructor
  · intro h
    apply Nat.not_even_iff_odd.mp
    intro ev
    have e := (completeBipartite_euler (Fin 2) W).mpr ⟨by decide,ev⟩
    have z := G.even_iff_no_odd.mp (G.euler_iff.mp e).2
    exact (by decide : (0:ℕ) ≠ 2) (z.symm.trans h)
  intro odd
  have ne : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ W) ≠ .inl 1 := by simp
  have par : G.EndParity (.inl 0) (.inl 1) := by
    rintro (a|w)
    · unfold G
      rw [left_degree]
      fin_cases a <;> simp [Nat.not_even_iff_odd.mpr odd]
    unfold G
    rw [right_degree]
    simp
  rw [(G.odd_pair ne).mp par,card_pair ne]

theorem two_by_trail : Chain.HasEulerTrail (completeBipartite (Fin 2) W).step := by
  rcases Nat.even_or_odd (Fintype.card W) with e|o
  · exact ((completeBipartite_euler (Fin 2) W).mpr ⟨by decide,e⟩).hasTrail
  obtain ⟨a,b,_,h⟩ := (two_by_open W).mpr o
  exact ⟨a,b,h⟩

end

theorem two_by_two_exception : Chain.HasEulerTrail (completeBipartite (Fin 2) (Fin 2)).step ∧
    ¬Odd (Fintype.card (Fin 2)) := ⟨two_by_trail _,by decide⟩

def sevenBridges : UGraph (Fin 4) (Fin 7) :=
  ⟨inferInstance, ![s(0,1),s(0,1),s(1,2),s(1,2),s(0,3),s(1,3),s(2,3)]⟩

theorem bridge_degrees : ∀ v, sevenBridges.degree v = ![3,5,3,3] v := by decide +kernel

theorem koenigsberg : ¬sevenBridges.Eulerian ∧ ¬Chain.HasEulerTrail sevenBridges.step := by
  have n : #sevenBridges.oddVertices = 4 := by decide +kernel
  have no : ¬Chain.HasEulerTrail sevenBridges.step :=
    fun h => (by decide : ¬ 4 ≤ 2) (n ▸ (sevenBridges.euler_trail_iff.mp h).2)
  exact ⟨fun h => no h.hasTrail,no⟩

end Xu.UGraph
