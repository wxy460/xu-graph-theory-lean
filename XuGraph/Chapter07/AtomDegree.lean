import XuGraph.Chapter07.FragmentSides
import XuGraph.Chapter07.OrbitDegrees

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

theorem fringe_card_sum (D : DGraph V E) (A : Finset V) :
    A.card + (D.fringe A).card + (D.exterior A).card = D.order := by
  rw [← card_union_of_disjoint (D.fringe_disjoint A),exterior,card_compl,
    Nat.add_sub_of_le (card_le_univ _)]
  rfl

theorem fringe_mono_one (D : DGraph V E) {x : V} (i : x ∈ A) :
    D.fringe {x} ⊆ (A.erase x) ∪ D.fringe A := by
  intro y j
  obtain ⟨ne,w,m,p⟩ := mem_fringe.mp j
  obtain rfl := mem_singleton.mp m
  exact mem_union.mpr (if v : y ∈ A then .inl (mem_erase.mpr
    ⟨fun e => ne (mem_singleton.mpr e),v⟩) else .inr (mem_fringe.mpr ⟨v,_,i,p⟩))

theorem atom_pos (a : D.KAtom A) : 1 ≤ D.atomicNumber := (atomic_bounds a).1

variable [Fintype E] [DecidableEq V]

theorem fringe_one (s : D.Simple) (x : V) : (D.fringe {x}).card = D.outDegree x := by
  rw [out_eq_row s,countRow]
  apply congrArg Finset.card
  ext y
  rw [mem_fringe,mem_filter]
  simp only [mem_univ,true_and,mem_singleton,exists_eq_left]
  exact and_iff_right_of_imp fun p e => D.arc_distinct s p e.symm

theorem Fragment.degree_bound (s : D.Simple) (f : D.Fragment A) :
    D.minDegree + 1 ≤ D.vertexConnectivity + A.card := by
  rcases f with ⟨B,h⟩|⟨B,h⟩
  · obtain ⟨x,i⟩ := h.left
    have t := (D.side_bounds s h.toGap).1 x i
    have := D.min_lesser x
    have := h.size
    omega
  obtain ⟨x,i⟩ := h.right
  have t := (D.side_bounds s h.toGap).2 x i
  have := D.min_lesser x
  have := h.size
  omega

theorem singleton_out (c : D.Strong) (s : D.Simple)
    (f : ∃ A, D.KAtom A) (t : D.outDegree x = D.vertexConnectivity) :
    D.PositiveAtom {x} := by
  obtain ⟨A,a⟩ := f
  obtain ⟨p,l⟩ := atomic_bounds a
  have q := fringe_card_sum D {x}
  rw [fringe_one s,t,card_singleton] at q
  have g := exterior_gap (singleton_nonempty x) (D := D) (card_pos.mp (by omega))
  have r : D.KSides {x} (D.exterior {x}) :=
    ⟨g,c,by rw [card_singleton];omega⟩
  have b := r.left_bound
  rw [card_singleton] at b
  exact ⟨⟨_,r⟩,by rw [card_singleton];omega⟩

theorem min_attained (D : DGraph V E) :
    (∃ x, D.outDegree x = D.minDegree) ∨ ∃ x, D.inDegree x = D.minDegree := by
  haveI := D.vertices
  rcases le_total D.minOut D.minIn with h|h
  · rw [minDegree,min_eq_left h]
    obtain ⟨x,_,a⟩ := exists_mem_eq_inf' univ_nonempty D.outDegree
    exact .inl ⟨x,a.symm⟩
  rw [minDegree,min_eq_right h]
  obtain ⟨x,_,a⟩ := exists_mem_eq_inf' univ_nonempty D.inDegree
  exact .inr ⟨x,a.symm⟩

omit [Fintype E] [DecidableEq V] in
theorem KAtom.strong (a : D.KAtom A) : D.Strong :=
  a.1.elim (fun f => f.choose_spec.strong) (fun f => f.choose_spec.strong)

theorem KAtom.singleton_iff (a : D.KAtom A) (s : D.Simple) :
    A.card = 1 ↔ D.vertexConnectivity = D.edgeConnectivity ∧ D.edgeConnectivity = D.minDegree := by
  constructor
  · intro q
    have := a.1.degree_bound s
    obtain ⟨l,r⟩ := D.whitney
    constructor <;> omega
  rintro ⟨i,j⟩
  have h : D.vertexConnectivity = D.minDegree := i.trans j
  have p : D.atomicNumber = 1 := by
    rcases D.min_attained with ⟨x,t⟩|⟨x,t⟩
    · exact (singleton_out a.strong s ⟨A,a⟩ (t.trans h.symm)).2.symm.trans (card_singleton x)
    have r : D.reverse.KAtom A := ⟨reverse_fragment.mpr a.1,by rw [reverse_atomic,a.2]⟩
    have q := singleton_out r.strong (D.reverse_simple s) ⟨A,r⟩ (x := x)
      (by rw [(D.reverse_degrees x).1,reverse_vertex,h,t])
    rw [← reverse_atomic D,← q.2,card_singleton]
  exact a.2.trans p

theorem atomic_eq_one (s : D.Simple) (c : D.Strong) (p : ∃ x y, x ≠ y ∧ ¬D.Arc x y) :
    D.atomicNumber = 1 ↔
      D.vertexConnectivity = D.edgeConnectivity ∧ D.edgeConnectivity = D.minDegree := by
  obtain ⟨A,a⟩ := has_atom c p
  rw [← a.2,a.singleton_iff s]

end DGraph

end
end Xu
