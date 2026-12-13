import XuGraph.Chapter05.Itinerary
import XuGraph.Chapter02.ShortestTrees
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.Salesman

variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W} {x y z : V}
variable [AddCommMonoid W] [LinearOrder W]

structure Closure (G : UGraph V E) (w : E → W) (d : V → V → W) : Prop where
  attain : ∀ x y, ∃ p : G.Walk x y, p.pathWeight w = d x y
  lower : ∀ {x y} (p : G.Walk x y), d x y ≤ p.pathWeight w

theorem Closure.connected (m : Closure G w d) : G.Connected := by
  intro a b
  obtain ⟨p,_⟩ := m.attain a b
  exact p.reach

theorem Closure.unique {d' : V → V → W} (m : Closure G w d) (a : Closure G w d') : d = d' := by
  funext x y
  obtain ⟨p,b⟩ := m.attain x y
  obtain ⟨q,c⟩ := a.attain x y
  exact le_antisymm ((m.lower q).trans_eq c) ((a.lower p).trans_eq b)

theorem Closure.edge (m : Closure G w d) {e : E} (a : G.ends e = s(x,y)) :
    d x y ≤ w e := by
  simpa [Chain.pathWeight,Chain.edges] using (m.lower (.cons e a (.nil _)))

theorem Closure.reverse_le (m : Closure G w d) (x y : V) : d y x ≤ d x y := by
  obtain ⟨p,b⟩ := m.attain x y
  have u := m.lower (p.reverse fun _ _ _ h => h.trans (Sym2.eq_swap ..))
  rw [← b]
  simpa [Chain.pathWeight,Chain.reverse_edges] using u

theorem Closure.triangle (m : Closure G w d) (x y z : V) : d x z ≤ d x y + d y z := by
  obtain ⟨p,b⟩ := m.attain x y
  obtain ⟨q,c⟩ := m.attain y z
  rw [← b,← c]
  simpa [Chain.pathWeight,Chain.append_edges] using m.lower (p.append q)

theorem lift_walk (p : G.Walk x y) :
    ∃ q : G.symmetric.DirectedWalk x y, q.edges.map Prod.fst = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons u v _ e a p ih =>
    obtain ⟨q,b⟩ := ih
    have s : s((G.ends e).out.1,(G.ends e).out.2) = s(u,v) := (G.ends e).out_eq.trans a
    rcases Sym2.eq_iff.mp s with ⟨i,j⟩|⟨i,j⟩
    · exact ⟨.cons (e,false) (Prod.ext i j) q,congrArg (e :: ·) b⟩
    exact ⟨.cons (e,true) (Prod.ext j i) q,congrArg (e :: ·) b⟩

theorem of_symmetric (m : ∀ i j, G.symmetric.HasDistance (w ∘ Prod.fst) i j (d i j)) :
    Closure G w d := by
  constructor
  · intro i j
    obtain ⟨p,_,b⟩ := m i j
    obtain ⟨q,_,a⟩ := G.paired_project p
    exact ⟨q,by simpa [Chain.pathWeight,a] using b⟩
  intro i j q
  obtain ⟨p,⟨_,b⟩,e⟩ := m i j
  obtain ⟨l,u⟩ := lift_walk q
  rw [← e,Chain.pathWeight,Chain.pathWeight,← u,List.map_map]
  exact b l

variable [IsOrderedCancelAddMonoid W]

theorem Closure.shortest (m : Closure G w d) (pos : ∀ e, 0 ≤ w e) (x y : V) :
    ∃ p : G.Walk x y, p.WeightedShortest w ∧ p.pathWeight w = d x y := by
  obtain ⟨p,b⟩ := m.attain x y
  obtain ⟨q,u,_,t⟩ := p.erase_repetitions
  have k : q.pathWeight w ≤ d x y := by
    rw [← b]
    exact (t.map w).sum_le_sum (fun a h => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      exact pos e)
  exact ⟨q,⟨q.simple_path (ends := G.ends) (fun _ _ _ a => a) u,fun r => k.trans (m.lower r)⟩,
    k.antisymm (m.lower q)⟩

theorem Closure.distances (m : Closure G w d) (pos : ∀ e, 0 ≤ w e) : Distances d := by
  have a (x y : V) : 0 ≤ d x y := by
    obtain ⟨p,b⟩ := m.attain x y
    exact (p.weight_nonneg pos).trans_eq b
  exact ⟨fun v => le_antisymm (m.lower (.nil v)) (a v v),
    fun i j => le_antisymm (m.reverse_le j i) (m.reverse_le i j),a,m.triangle⟩

theorem Closure.positive (m : Closure G w d) (pos : ∀ e, 0 < w e) (h : x ≠ y) :
    0 < d x y := by
  obtain ⟨p,b⟩ := m.attain x y
  rw [← b]
  cases p with
  | nil => exact (h rfl).elim
  | cons e _ q =>
    rw [Chain.weight_cons]
    exact add_pos_of_pos_of_nonneg (pos e) (q.weight_nonneg (fun i => (pos i).le))

theorem Distances.walk_bound (m : Distances d) (lo : ∀ e a b, G.ends e = s(a,b) → d a b ≤ w e)
    (p : G.Walk x y) : d x y ≤ p.pathWeight w := by
  induction p with
  | nil x => exact (m.self x).le
  | cons e k q ih =>
    rw [Chain.weight_cons]
    exact (m.triangle _ _ _).trans (add_le_add (lo _ _ _ k) ih)

theorem from_dijkstra [Fintype V] [DecidableEq V] [DecidableEq E]
    (es : List (E × Bool)) (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) (c : G.Connected) :
    Closure G w (fun i j => (G.symmetric.shortestRun (w ∘ Prod.fst) es i).dist j) :=
  of_symmetric fun i j => G.symmetric.distances_of_tree _
    (G.symmetric.dijkstra_correct _ es i all (fun e => pos e.1) (G.symmetric_strong.mpr c i)) j

theorem closure_exists [Fintype V] [Fintype E] (pos : ∀ e, 0 ≤ w e) (c : G.Connected) :
    ∃ d, Closure G w d := by
  classical
  exact ⟨_,from_dijkstra Finset.univ.toList (by simp) pos c⟩

end Xu.Salesman
