import XuGraph.Chapter01.ChainMap
import XuGraph.Chapter01.Decomposition
import XuGraph.Chapter01.Distance
import Mathlib.Algebra.Ring.Parity

namespace Xu.Chain
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {k : ℕ}

def IsCycle (p : Chain R x x) :=
  0 < p.length ∧ p.vertices.tail.Nodup ∧ p.Trail

def OddCycle (p : Chain R x x) := p.IsCycle ∧ Odd p.length
def EvenCycle (p : Chain R x x) := p.IsCycle ∧ Even p.length

def IsCircuit (p : Chain R x x) := 0 < p.length ∧ p.Trail

def OddCircuit (p : Chain R x x) := p.IsCircuit ∧ Odd p.length
def EvenCircuit (p : Chain R x x) := p.IsCircuit ∧ Even p.length

theorem IsCycle.mem_tail {v : V} {p : Chain R x x} (h : p.IsCycle) (m : v ∈ p.vertices) :
    v ∈ p.vertices.tail := by
  rw [p.first_tail] at m
  rcases List.mem_cons.mp m with rfl|m
  · rw [p.last_of_tail h.1]
    exact List.mem_append_right _ List.mem_cons_self
  exact m

theorem IsCycle.outside [Fintype V] {p : Chain R x x} (h : p.IsCycle)
    (lt : p.length < Fintype.card V) : ∃ v, v ∉ p.vertices := by
  classical
  have b : p.vertices.tail.toFinset.card < (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup h.2.1,List.length_tail,p.length_vertices,
      Nat.add_sub_cancel,Finset.card_univ]
    exact lt
  obtain ⟨w,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card b
  exact ⟨w,fun m => out (List.mem_toFinset.mpr (h.mem_tail m))⟩

theorem IsCycle.cycle {p : Chain R x x} (h : p.IsCycle) : p.Cycle :=
  ⟨rfl,h.2.2,(List.dropLast_sublist _).nodup h.2.1⟩

theorem IsCycle.circuit {p : Chain R x x} (h : p.IsCycle) : p.IsCircuit := ⟨h.1,h.2.2⟩

theorem IsCircuit.circuit {p : Chain R x x} (h : p.IsCircuit) : p.Circuit := ⟨rfl,h.2⟩

def CycleAt (R : E → V → V → Prop) (x : V) (n : ℕ) :=
  ∃ p : Chain R x x, p.IsCycle ∧ p.length = n

def CycleLength (R : E → V → V → Prop) (n : ℕ) := ∃ x, CycleAt R x n

def HasOddCycle (R : E → V → V → Prop) :=
  ∃ x, ∃ p : Chain R x x, p.OddCycle

def HasOddCircuit (R : E → V → V → Prop) :=
  ∃ x, ∃ p : Chain R x x, p.OddCircuit

def Acyclic (R : E → V → V → Prop) := ¬ ∃ n, CycleLength R n

def ShortestCycle (p : Chain R x x) :=
  p.IsCycle ∧ ∀ n, CycleLength R n → p.length ≤ n

def LongestCycle (p : Chain R x x) :=
  p.IsCycle ∧ ∀ n, CycleLength R n → n ≤ p.length

noncomputable def girth (R : E → V → V → Prop) : ℕ∞ :=
  ⨅ n : {k // CycleLength R k}, (n.val : ℕ∞)

noncomputable def circumference (R : E → V → V → Prop) : ℕ∞ :=
  ⨆ n : {k // CycleLength R k}, (n.val : ℕ∞)

theorem girth_le (h : CycleLength R k) : girth R ≤ k :=
  iInf_le (fun n : {j // CycleLength R j} => (n.val : ℕ∞)) ⟨k,h⟩

theorem shortest_girth {p : Chain R x x} (h : p.ShortestCycle) : girth R = p.length :=
  le_antisymm (girth_le ⟨x,p,h.1,rfl⟩) (le_iInf fun n => ENat.coe_le_coe.mpr (h.2 _ n.property))

theorem longest_circumference {p : Chain R x x} (h : p.LongestCycle) :
    circumference R = p.length := by
  apply le_antisymm
  · exact iSup_le fun n => ENat.coe_le_coe.mpr (h.2 _ n.property)
  · exact le_iSup (fun n : {j // CycleLength R j} => (n.val : ℕ∞)) ⟨_,x,p,h.1,rfl⟩

theorem girth_top : girth R = ⊤ ↔ Acyclic R := by
  refine ⟨fun h ⟨n,hn⟩ => (ENat.coe_ne_top n) (top_unique (h ▸ girth_le hn)),?_⟩
  exact fun h => iInf_eq_top.mpr fun n => (h ⟨_,n.property⟩).elim

theorem CycleLength.bound [Fintype V] (h : CycleLength R k) : 0 < k ∧ k ≤ Fintype.card V := by
  obtain ⟨x,p,hp,rfl⟩ := h
  have le := List.Nodup.length_le_card hp.2.1
  rw [List.length_tail,p.length_vertices,Nat.add_sub_cancel] at le
  exact ⟨hp.1,le⟩

theorem extrema [Fintype V] (h : ¬ Acyclic R) :
    (∃ x, ∃ p : Chain R x x, p.ShortestCycle) ∧ (∃ y, ∃ q : Chain R y y, q.LongestCycle) := by
  classical
  let S := (Finset.range (Fintype.card V+1)).filter (CycleLength R)
  have mem (n : ℕ) : n ∈ S ↔ CycleLength R n :=
    ⟨fun m => (Finset.mem_filter.mp m).2,
      fun p => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le p.bound.2),p⟩⟩
  obtain ⟨n,hn⟩ := not_not.mp h
  have ne : S.Nonempty := ⟨n,(mem n).mpr hn⟩
  obtain ⟨x,p,hp,ep⟩ := (mem _).mp (S.min'_mem ne)
  obtain ⟨y,q,hq,eq⟩ := (mem _).mp (S.max'_mem ne)
  exact ⟨⟨x,p,hp,fun i hi => ep.trans_le (S.min'_le _ ((mem i).mpr hi))⟩,
    ⟨y,q,hq,fun i hi => (S.le_max' _ ((mem i).mpr hi)).trans_eq eq.symm⟩⟩

variable [Fintype V]

def PancyclicFrom (R : E → V → V → Prop) (g : ℕ) :=
  ∀ n, g ≤ n → n ≤ Fintype.card V → CycleLength R n

def VertexPancyclicFrom (R : E → V → V → Prop) (g : ℕ) :=
  ∀ x n, g ≤ n → n ≤ Fintype.card V → CycleAt R x n

def Pancyclic (R : E → V → V → Prop) := PancyclicFrom R 3

def VertexPancyclic (R : E → V → V → Prop) := VertexPancyclicFrom R 3

def VertexEvenPancyclic (R : E → V → V → Prop) :=
  ∀ x n, Even n → 4 ≤ n → n ≤ Fintype.card V → CycleAt R x n

end Xu.Chain

namespace Xu
variable {V E : Type*}
abbrev UGraph.step (G : UGraph V E) := fun e x y => G.ends e = s(x,y)
abbrev DGraph.step (D : DGraph V E) := fun e x y => D.ends e = (x,y)
end Xu
