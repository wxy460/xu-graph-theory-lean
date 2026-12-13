import XuGraph.Chapter04.RouteSearch
import XuGraph.Chapter04.CostTable

namespace Xu.FlowTable
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ) (f : Fin m → ℕ)
  {l : List (Fin m × Bool)}

def lineCost (l : List (Fin m × Bool)) : ℤ :=
  (l.map fun i => if i.2 then - b i.1 else b i.1).sum

def paths := T.graph.paired.boundedPaths T.adj (Marking.positive T.limit f) (sink n)
  (n+2) 0 [0]

def circuits := (List.finRange (n+2)).flatMap fun x =>
  T.graph.paired.boundedPaths T.adj (Marking.positive T.limit f) x (n+2) x []

def score (n : ℕ) (l : List (Fin m × Bool)) := lineCost b l * (n + 3 : ℤ) + l.length

def byCost :=
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  (T.paths f).argmin (score b n)

def findNegative := (T.circuits f).find? (fun l => decide (lineCost b l < 0))

theorem line_cost {x y} (p : T.graph.paired.DirectedWalk x y) :
    (lineCost b p.edges : ℝ) = (T.priced b).charge p := by
  simp [CostNetwork.charge,Chain.pathWeight,lineCost,priced,Function.comp_def,
    apply_ite Int.cast]
  rfl

theorem label_ok (h : T.Valid f) :
    (fun e => Marking.positive T.limit f e = true) = (T.priced b).available (lift f) :=
  funext fun e => propext (Marking.agrees (N := T.network) (f := f) (c := T.limit)
    Marking.nat_arithmetic (fun _ => rfl) (T.valid h).1.1 e)

theorem paths_iff (h : T.Valid f) :
    l ∈ T.paths f ↔ ∃ p : T.network.Route, p.edges = l ∧ T.network.Augmenting (lift f) p := by
  rw [paths,DGraph.boundedPaths_iff _ _ _ T.covers,T.label_ok 0 f h]
  constructor
  · rintro ⟨p,rfl,_,a,d,u⟩
    refine ⟨p,rfl,?_,a⟩
    change p.vertices.Nodup
    rw [DGraph.head_sequence] at d u ⊢
    exact List.nodup_cons.mpr ⟨fun k => u 0 k List.mem_cons_self,d⟩
  rintro ⟨p,rfl,s,a⟩
  have d := List.Nodup.length_le_card s
  rw [Chain.length_vertices,Fintype.card_fin] at d
  refine ⟨p,rfl,Nat.le_of_succ_le d,a,(List.tail_sublist _).nodup s,?_⟩
  intro v i j
  obtain rfl := List.mem_singleton.mp j
  unfold Chain.Simple at s
  erw [T.network.graph.paired.head_sequence] at s i
  exact (List.nodup_cons.mp s).1 i

theorem circuits_iff (h : T.Valid f) :
    l ∈ T.circuits f ↔ ∃ x, ∃ p : T.graph.paired.DirectedWalk x x, p.edges = l ∧
      T.graph.paired.Allowed ((T.priced b).available (lift f)) p ∧ p.vertices.tail.Nodup := by
  rw [circuits,List.mem_flatMap]
  constructor
  · rintro ⟨x,_,a⟩
    rw [DGraph.boundedPaths_iff _ _ _ T.covers,T.label_ok b f h] at a
    obtain ⟨p,rfl,_,s,d,_⟩ := a
    exact ⟨x,p,rfl,s,d⟩
  rintro ⟨x,p,rfl,s,d⟩
  refine ⟨x,by simp,?_⟩
  rw [DGraph.boundedPaths_iff _ _ _ T.covers,T.label_ok b f h]
  have t := d.length_le_card
  rw [List.length_tail,Chain.length_vertices,Fintype.card_fin] at t
  exact ⟨p,rfl,by simpa using t,s,d,by simp⟩

end Xu.FlowTable
