import XuGraph.Chapter07.BoxCounter

namespace Xu
section
namespace Boxes.Counter

def code (p : Node) : Fin 8 :=
  ⟨p.1.val + 4*p.2.val,by omega⟩

theorem positions : Function.Bijective code := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

def neighbors (i : ℕ) := [i ^^^ 1,i ^^^ 3,i ^^^ 4]

theorem moves (a b : Node) : Q.Arc a b ↔ (code b).val ∈ neighbors (code a).val := by
  rw [arcs]
  revert a b
  unfold UGraph.Adj
  decide +kernel

def selected (k : ℕ) := (List.range 8).filter (fun i => k.testBit i)

def crossings (k : ℕ) :=
  (selected k).flatMap fun i => ((neighbors i).filter fun j => !(k.testBit j)).map (fun j => (i,j))

def border (k : ℕ) := ((crossings k).map Prod.snd).eraseDups

def outer (k : ℕ) := (List.range 8).filter fun i => !(k.testBit i) && !(border k).contains i

def profiles := (List.range 254).map (·+1)

def minVertex := profiles.filter fun k => !(outer k).isEmpty && (border k).length == 3

def minEdge := profiles.filter fun k => (crossings k).length == 3

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem at_228 : selected 228 = [2,5,6,7] ∧ (border 228).toFinset = {1,3,4} ∧
    outer 228 = [0] ∧ (crossings 228).length = 6 ∧ side.image (fun p => (code p).val) = {2,5,6,7}
    ∧ cut.image (fun p => (code p).val) = {1,3,4} := by decide +kernel

theorem count_vertex : minVertex = [1,2,4,8,16,27,32,39,64,78,114,128,141,177,216,228] := by
  decide +kernel

theorem count_edge : minEdge = [1,2,4,8,16,32,64,127,128,191,223,239,247,251,253,254] := by
  decide +kernel

end Boxes.Counter

end
end Xu
