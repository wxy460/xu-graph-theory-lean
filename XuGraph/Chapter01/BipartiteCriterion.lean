import XuGraph.Chapter01.OddWalk
import XuGraph.Chapter01.Connectivity

namespace Xu
variable {V E : Type*}

namespace UGraph
variable (G : UGraph V E)

theorem parts_nontrivial (h : G.Bipartite) : Nontrivial V := by
  obtain ⟨f,onto,_⟩ := h
  obtain ⟨x,hx⟩ := onto true
  obtain ⟨y,hy⟩ := onto false
  exact ⟨x,y,fun e => by rw [e,hy] at hx;contradiction⟩

theorem bipartite_of_coloring [Nontrivial V]
    (f : V → Bool) (valid : ∀ x y, G.Adj x y → f x ≠ f y) : G.Bipartite := by
  classical
  by_cases has : ∃ x y, G.Adj x y
  · obtain ⟨x,y,h⟩ := has
    have ne := valid x y h
    refine ⟨f,?_,valid⟩
    intro b
    by_cases eq : f x = b
    · exact ⟨x,eq⟩
    exact ⟨y,by cases hx : f x <;> cases hy : f y <;> cases b <;> simp_all⟩
  obtain ⟨x,y,ne⟩ := exists_pair_ne V
  refine ⟨fun z => decide (z = x),?_,fun a b h => (has ⟨a,b,h⟩).elim⟩
  rintro (_|_)
  · exact ⟨y,decide_eq_false ne.symm⟩
  · exact ⟨x,decide_eq_true rfl⟩

theorem no_odd_of_bipartite (h : G.Bipartite) : ¬Chain.HasOddCycle G.step := by
  obtain ⟨f,_,col⟩ := h
  exact Chain.no_odd_of_coloring f fun e a b m => col a b ⟨e,m⟩

theorem bipartite_iff_no_odd :
    G.Bipartite ↔ Nontrivial V ∧ ¬Chain.HasOddCycle G.step := by
  refine ⟨fun h => ⟨G.parts_nontrivial h,G.no_odd_of_bipartite h⟩,?_⟩
  rintro ⟨nt,h⟩
  let root := fun x : V => (Quotient.mk G.related x).out
  have r (x : V) : G.related.r (root x) x := Quotient.exact (Quotient.out_eq _)
  have same : ∀ ⦃e u v⦄, G.step e u v → root u = root v :=
    fun e _ _ a => congrArg Quotient.out (Quotient.sound (show G.related.r _ _ from .single ⟨e,a⟩))
  obtain ⟨f,col⟩ := Chain.color_by_parity root (R := G.step) (ends := G.ends)
    (fun v => Chain.of_reach (r v)) (fun v => Chain.of_reach (G.related.symm (r v)))
    same (fun _ _ _ e => e) h
  exact G.bipartite_of_coloring f fun _ _ ⟨e,a⟩ => col (e := e) a

end UGraph
namespace DGraph
variable (D : DGraph V E)

def Bipartite := D.underlying.Bipartite

theorem bipartite_iff_no_odd :
    D.Bipartite ↔ Nontrivial V ∧ ¬ Chain.HasOddCycle D.underlying.step :=
  D.underlying.bipartite_iff_no_odd

theorem proper_underlying {f : V → Bool}
    (h : ∀ ⦃e u v⦄, D.step e u v → f u ≠ f v) {x y : V}
    (a : D.underlying.Adj x y) : f x ≠ f y := by
  rcases (D.underlying_adj x y).mp a with ⟨e,b⟩|⟨e,b⟩
  · exact h (e := e) b
  · exact Ne.symm (h (e := e) b)

theorem color_of_strong (s : D.Strong) (h : ¬Chain.HasOddCycle D.step) :
    ∃ f : V → Bool, ∀ ⦃e u v⦄, D.step e u v → f u ≠ f v := by
  obtain ⟨x⟩ := D.vertices
  exact Chain.color_by_parity (fun _ => x) (fun v => Chain.of_reach (s x v))
    (fun v => Chain.of_reach (s v x)) (fun _ _ _ _ => rfl) D.compatible h

theorem no_directed_odd (h : D.Bipartite) : ¬Chain.HasOddCycle D.step := by
  obtain ⟨f,_,col⟩ := h
  exact Chain.no_odd_of_coloring f fun e a b m => col a b ⟨e,D.compatible m⟩

theorem strong_bipartite_iff_cycle (s : D.Strong) :
    D.Bipartite ↔ Nontrivial V ∧ ¬ Chain.HasOddCycle D.step := by
  refine ⟨fun h => ⟨D.underlying.parts_nontrivial h,D.no_directed_odd h⟩,?_⟩
  rintro ⟨nt,h⟩
  obtain ⟨f,col⟩ := D.color_of_strong s h
  exact D.underlying.bipartite_of_coloring f fun _ _ => D.proper_underlying col

theorem strong_bipartite_iff_circuit (s : D.Strong) :
    D.Bipartite ↔ Nontrivial V ∧ ¬ Chain.HasOddCircuit D.step := by
  rw [← Chain.odd_cycle_iff_circuit D.compatible,D.strong_bipartite_iff_cycle s]

theorem directed_of_odd (s : D.Strong) (h : Chain.HasOddCircuit D.underlying.step) :
    Chain.HasOddCircuit D.step ∧ Chain.HasOddCycle D.step := by
  rw [← Chain.odd_cycle_iff_circuit D.compatible,and_self]
  by_contra no
  obtain ⟨f,col⟩ := D.color_of_strong s no
  have odd := (Chain.odd_cycle_iff_circuit (R := D.underlying.step)
    (ends := D.underlying.ends) (fun _ _ _ e => e)).mpr h
  exact Chain.no_odd_of_coloring f (fun e _ _ a => D.proper_underlying col ⟨e,a⟩) odd

def isolated : DGraph Unit Empty := ⟨inferInstance,Empty.elim⟩

theorem isolated_exception :
    isolated.Strong ∧ ¬isolated.Bipartite ∧ ¬ Chain.HasOddCircuit isolated.step ∧
      ¬ Chain.HasOddCycle isolated.underlying.step := by
  have none : ¬isolated.Bipartite := fun h =>
    (not_nontrivial_iff_subsingleton.mpr inferInstance) (isolated.underlying.parts_nontrivial h)
  rw [← Chain.odd_cycle_iff_circuit isolated.compatible]
  exact ⟨by rintro ⟨⟩ ⟨⟩;exact .refl,none,
    Chain.no_odd_of_coloring (fun _ => false) (fun e => nomatch e),
    Chain.no_odd_of_coloring (fun _ => false) (fun e => nomatch e)⟩

end DGraph
end Xu
