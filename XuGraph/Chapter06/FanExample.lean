import XuGraph.Chapter06.FanSequence

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

namespace Figure68

def L : Fin 10 → Fin 11 × Fin 11 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(2,7),(3,8),(4,9),(5,10)]

def graph : UGraph (Fin 11) (Fin 10) := ⟨inferInstance,fun i => s((L i).1,(L i).2)⟩

def spoke (r : ℕ) : Fin 10 := ⟨r%5,by omega⟩

def leaf (r : ℕ) : Fin 11 := ⟨r%5+1,by omega⟩

def initial : Fin 10 → Fin 5 := ![0,0,1,2,3,4,4,4,4,0]

def displayColor (t : Fin 6) (e : Fin 10) : Fin 5 :=
  if h : e.val < 5 ∧ e.val < t.val then ⟨e.val,by omega⟩ else initial e

def progress (t : Fin 6) (e : Fin 10) : ℕ :=
  if e.val = t.val ∧ t.val < 5 then 0 else (displayColor t e).val + 1

theorem simple : graph.Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

theorem fan : graph.VizingFan Set.univ initial 0 spoke leaf 4 := by
  refine ⟨by decide,fun _ _ => trivial,?_,?_,?_,?_⟩
  · intro t p
    interval_cases t <;> rfl
  · intro r t p u
    exact fun b => (show r+1 ≠ t+1 by omega)
      (by simpa [leaf,Nat.mod_eq_of_lt (show r < 5 by omega),
        Nat.mod_eq_of_lt (show t < 5 by omega)] using congrArg Fin.val b)
  · unfold EdgeProper Inc
    simp only [Set.mem_diff,Set.mem_univ,Set.mem_singleton_iff,true_and]
    decide +kernel
  intro i p
  unfold Missing Inc
  simp only [Set.mem_diff,Set.mem_univ,Set.mem_singleton_iff,true_and]
  interval_cases i <;> decide +kernel

theorem stages (t : Fin 5) : displayColor t.castSucc = VizingFan.rotate initial spoke t.val := by
  funext e
  by_cases b : e.val < t.val
  · have a : e = spoke e.val := Fin.ext (by simp [spoke,Nat.mod_eq_of_lt (show e.val < 5 by omega)])
    have p := fan.colors (t := t.val) (by omega) b
    rw [← a] at p
    rw [p]
    have u : ∀ i : Fin 10, i.val < 4 →
        ∀ t : Fin 5, i.val < t.val → displayColor t.castSucc i = initial (spoke (i.val+1)) := by
      decide +kernel
    exact u e (by omega) t b
  rw [VizingFan.same _ _ (by
    intro i u a
    have v := congrArg Fin.val a
    simp [spoke,Nat.mod_eq_of_lt (show i < 5 by omega)] at v
    omega)]
  simp [displayColor,b]

theorem shift_ok (t : Fin 5) :
    graph.EdgeProper (Set.univ \ {spoke t.val}) (displayColor t.castSucc) := by
  rw [stages]
  exact fan.valid simple.1 (by omega)

theorem finished : graph.EdgeColoring 5 (displayColor 5) := by
  unfold EdgeColoring EdgeAdj Inc
  decide +kernel

theorem blocked : ∀ i : Fin 5, ∃ e : Fin 10, e ≠ 0 ∧ initial e = i ∧
    (graph.Inc e 0 ∨ graph.Inc e 1) := by
  unfold Inc
  decide +kernel

theorem optimal : graph.chiEdge = 5 := by
  have d : graph.degree 0 = 5 := by decide +kernel
  exact le_antisymm (chiEdge_le.mpr ⟨_,finished⟩)
    (d.symm.le.trans ((graph.degree_top 0).trans (Loopless.edge_lower (G := graph) simple.1)))

end Figure68

end Xu.UGraph
