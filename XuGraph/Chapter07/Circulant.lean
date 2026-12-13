import XuGraph.Chapter07.OrbitDegrees
import XuGraph.Chapter07.OrientedCycleGroup
import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter03.PolygonOrder

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Circulant
variable [NeZero n]

def directed (S : Finset (Fin n)) : DGraph (Fin n) (Fin n × S) :=
  ⟨inferInstance,fun e => (e.1,e.1+e.2.val)⟩

variable {S : Finset (Fin n)}

theorem arc (S : Finset (Fin n)) (i j : Fin n) :
    (directed S).Arc i j ↔ j-i ∈ S := by
  constructor
  · rintro ⟨⟨x,s⟩,p⟩
    change (x,x+s.val) = (i,j) at p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    simp
  intro h
  exact ⟨⟨i,⟨j-i,h⟩⟩,Prod.ext rfl (add_sub_cancel i j)⟩

theorem simple (h : 0 ∉ S) : (directed S).Simple := by
  constructor
  · rintro ⟨a,s⟩ t
    change a = a + s.val at t
    have e : s.val = 0 := add_left_cancel (t.symm.trans (add_zero _).symm)
    exact h (e ▸ s.property)
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  change (x,x+a.val) = (y,y+b.val) at e
  obtain ⟨rfl,f⟩ := Prod.mk.inj e
  exact Prod.ext rfl (Subtype.ext (add_left_cancel f))

theorem translate (S : Finset (Fin n)) (a i j : Fin n) :
    (directed S).Arc i j ↔ (directed S).Arc (a+i) (a+j) := by
  rw [arc,arc,add_sub_add_left_eq_sub]

theorem transitive (S : Finset (Fin n)) : (directed S).VertexTransitive :=
  fun i j => ⟨⟨Equiv.addLeft (j-i),translate S (j-i)⟩,sub_add_cancel _ _⟩

theorem regular (h : 0 ∉ S) : (directed S).Regular S.card := by
  have e : (directed S).outDegree 0 = S.card := by
    rw [DGraph.out_eq_row (simple h),countRow]
    congr 1
    ext
    simp [arc]
  rw [← e]
  exact DGraph.vertex_regular (simple h) (transitive _) _

theorem connected (h : 0 ∉ S) : (directed S).Strong ↔ (directed S).Connected :=
  DGraph.vertex_strong (simple h) (transitive S)

theorem reverse (h : 0 ∉ S) : (directed S).Isomorphic (directed S).reverse := by
  apply (DGraph.iso_iff (simple h).2 ((directed S).reverse_simple (simple h)).2).mpr
  refine ⟨Equiv.neg _,fun x y => ?_⟩
  have r (u v) : (directed S).reverse.Arc u v ↔ (directed S).Arc v u := by
    simp [DGraph.Arc,DGraph.reverse,Prod.ext_iff,and_comm]
  rw [r,arc,arc]
  simp [sub_eq_add_neg,add_comm]

omit [NeZero n] in
theorem unit_arc (i j : Fin (n+1)) :
    (directed {1}).Arc i j ↔ (DGraph.cycleGraph n).Arc i j := by
  rw [arc,mem_singleton,DGraph.ring_arc,sub_eq_iff_eq_add',eq_comm]

theorem complete (n : ℕ) [NeZero n] : (directed ((univ : Finset (Fin n)).erase 0)).Complete := by
  refine ⟨simple (notMem_erase _ _),fun x y ne => ?_⟩
  simp [arc,sub_ne_zero.mpr ne.symm]

def graph (S : Finset (Fin n)) (h : 0 ∉ S) : SimpleGraph (Fin n) where
  Adj i j := j-i ∈ S ∨ i-j ∈ S
  symm _ _ := Or.symm
  loopless := ⟨fun _ => by simp [h]⟩

def undirected (S : Finset (Fin n)) (h : 0 ∉ S) := UGraph.asGraph (graph S h)

theorem adj (h : 0 ∉ S) (i j : Fin n) :
    (undirected S h).Adj i j ↔ j-i ∈ S ∨ i-j ∈ S := UGraph.asGraph_adj (graph S h) _ _

theorem simple_graph (h : 0 ∉ S) : (undirected S h).Simple := UGraph.asGraph_simple _

theorem graph_transitive (h : 0 ∉ S) : (undirected S h).VertexTransitive := by
  intro i j
  refine ⟨⟨Equiv.addLeft (j-i),fun u v => ?_⟩,sub_add_cancel _ _⟩
  rw [adj,adj]
  simp [add_sub_add_left_eq_sub]

omit [NeZero n] in
theorem unit_adj (i j : Fin (n+3)) :
    (undirected {1} (by simp)).Adj i j ↔ (UGraph.cycleGraph (n+2)).Adj i j := by
  rw [adj,UGraph.Prism.rim_adj,mem_singleton,mem_singleton,
    sub_eq_iff_eq_add',sub_eq_iff_eq_add',eq_comm (a := j),eq_comm (a := i)]

end Circulant

end
end Xu
