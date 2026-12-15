import XuGraph.Chapter03.ShortPlaneFrame

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

def counts : ℕ → Evidence → ℕ × ℕ × ℕ
  | 0, _ => (0,0,0)
  | _+1, .circle _ => (0,1,0)
  | _+1, .blocks _ _ => (0,0,1)
  | k+1, .split _ _ _ l =>
      (l.map (counts k)).foldr (fun a b => (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)) (1,0,0)

def diagrams : List (ℕ × Evidence) :=
  [(5,tree5),(6,tree6),(7,tree7),(8,tree8),(9,tree9),(10,tree10)]

set_option maxHeartbeats 4000000 in
theorem sizes : diagrams.map (fun p => counts 7 p.2) =
    [(1,2,0),(2,6,0),(5,15,1),(12,51,7),(35,157,39),(110,663,198)] := by
  decide +kernel

end ShortPlane

end Xu.UGraph
