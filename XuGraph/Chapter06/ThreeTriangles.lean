import XuGraph.Chapter06.SixPlanar
import XuGraph.Chapter03.GridDrawing

namespace Xu.UGraph
open Finset

namespace ThreeTriangles
abbrev Node := Fin 10
abbrev Link (omitFirst : Bool) := Fin (if omitFirst then 23 else 24)

def lines : Fin 24 → Node × Node :=
  ([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(6,7),(7,8),(8,6),(0,3),(0,4),(1,4),
    (1,5),(2,5),(2,3),(3,6),(3,7),(4,7),(4,8),(5,8),(5,6),(6,9),(7,9),(8,9)] :
      List (Node × Node)).get

def pos : Node → Grid.Point :=
  ([(179,9),(353,307),(13,311),(180,79),(294,276),(71,279),(178,149),
    (230,239),(129,241),(177,209)] : List Grid.Point).get

def pens : Fin 24 → Fin 6 :=
  ([0,1,2,3,4,5,3,4,5,1,5,2,3,0,4,0,2,1,0,1,2,4,5,3] : List (Fin 6)).get

def index (d : Bool) : Link d → Fin 24 :=
  match d with
  | false => id
  | true => Fin.succ

def edge (d : Bool) (e : Link d) := lines (index d e)
def ink (d : Bool) (e : Link d) := pens (index d e)
abbrev graph (d : Bool) := Grid.graph (edge d)

def linked (d : Bool) (x y : Node) : Bool :=
  decide (∃ i, edge d i = (x,y) ∨ edge d i = (y,x))

def common (d : Bool) (i : Link d) :=
  univ.filter fun t => linked d (edge d i).1 t && linked d (edge d i).2 t

def heavy (d : Bool) := univ.filter fun i => 1 < (common d i).card

theorem linked_iff {d : Bool} {x y : Node} :
    linked d x y ↔ (graph d).Adj x y := by
  simp [linked,Adj,graph,Grid.graph,Prod.ext_iff]

theorem common_iff {d : Bool} {i : Link d} {t : Node} :
    t ∈ common d i ↔ (graph d).Adj (edge d i).1 t ∧ (graph d).Adj (edge d i).2 t := by
  simp [common,linked_iff]

theorem heavy_eq (d : Bool) : (graph d).doubled = heavy d := by
  ext i
  rw [mem_doubled,heavy,mem_filter,one_lt_card]
  refine ⟨?_,?_⟩
  · rintro ⟨x,y,q,u⟩
    have e : s((edge d i).1,(edge d i).2) = s(x,y) := q
    unfold AtMostTriangle at u
    push Not at u
    obtain ⟨v,w,r,t,a,b,n⟩ := u
    refine ⟨mem_univ _,v,common_iff.mpr ?_,w,common_iff.mpr ?_,n⟩ <;>
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  rintro ⟨_,v,h,w,p,n⟩
  obtain ⟨a,b⟩ := common_iff.mp h
  obtain ⟨r,t⟩ := common_iff.mp p
  exact ⟨_,_,rfl,fun j => n (j v w a b r t)⟩

set_option maxHeartbeats 6000000 in
theorem drawing (d : Bool) : Grid.test (edge d) pos := by cases d <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem counts (d : Bool) : (graph d).maxDegree = 6 ∧
    (graph d).doubled.card = if d then 19 else 24 := by
  rw [heavy_eq]
  cases d <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem colored (d : Bool) : (graph d).EdgeColoring 6 (ink d) := by
  have ok : ∀ i j, i ≠ j → ink d i = ink d j →
      (edge d i).1 ≠ (edge d j).1 ∧ (edge d i).1 ≠ (edge d j).2 ∧
      (edge d i).2 ≠ (edge d j).1 ∧ (edge d i).2 ≠ (edge d j).2 := by
    cases d <;> decide +kernel
  rintro i j ⟨ne,x,a,b⟩ t
  have h := ok i j ne t
  simp only [Inc,graph,Grid.graph,Sym2.mem_iff] at a b
  grind

theorem classes (d : Bool) : (graph d).Planar ∧ (graph d).ClassOne ∧
    (graph d).chiEdge = 6 := by
  have s := Grid.simple (drawing d)
  have e : (graph d).chiEdge = 6 := le_antisymm
    (chiEdge_le.mpr ⟨_,colored d⟩) ((counts d).1.ge.trans (Loopless.edge_lower (G := graph d) s.1))
  exact ⟨(Grid.straight (drawing d)).planar,⟨s,e.trans (counts d).1.symm⟩,e⟩

theorem after_deletion : (graph true).ClassOne :=
  (Grid.straight (drawing true)).planar.six_few (Grid.simple (drawing true))
    (counts true).1 (by rw [(counts true).2]; decide)

end ThreeTriangles

end Xu.UGraph
