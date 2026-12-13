import XuGraph.Chapter05.MetricClosure
import XuGraph.Chapter01.HamiltonEdge

namespace Xu.Salesman

variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W}
  {x y z : V} {l : List V} {R : E → V → V → Prop}

def Route (p : Chain R x x) := ∀ v, v ∈ p.vertices

theorem covers_iff (p : Chain R x x) : Route p ↔ ∀ v, v ∈ x :: p.interior := by
  cases p with
  | nil => rfl
  | @cons a b _ e h q =>
    have t := Chain.last_of_tail (q.cons e h) (Nat.succ_pos _)
    change q.vertices = _ at t
    unfold Route
    apply forall_congr'
    intro v
    change v ∈ x :: q.vertices ↔ _
    rw [t]
    simp only [List.mem_cons,List.mem_append]
    tauto

variable [AddCommMonoid W] [LinearOrder W]

def BestRoute (w : E → W) (p : Chain R x x) :=
  Route p ∧ ∀ y (q : Chain R y y), Route q → p.pathWeight w ≤ q.pathWeight w

def BestCycle (w : E → W) (p : Chain R x x) :=
  p.HamiltonCycle ∧ ∀ y (q : Chain R y y), q.HamiltonCycle → p.pathWeight w ≤ q.pathWeight w

def Problem (G : UGraph V E) (w : E → W) (a : W) :=
  ∃ x, ∃ p : G.Walk x x, BestRoute w p ∧ p.pathWeight w = a

omit [LinearOrder W] in
theorem append_cost (p : Chain R x y) (q : Chain R y z) (w : E → W) :
    (p.append q).pathWeight w = p.pathWeight w + q.pathWeight w := by
  simp [Chain.pathWeight,Chain.append_edges]

theorem Closure.expand (m : Closure G w d) (x y : V) (l : List V) :
    ∃ p : G.Walk x y, p.pathWeight w = via d x l y ∧ l ⊆ p.vertices := by
  induction l generalizing x with
  | nil =>
    obtain ⟨p,h⟩ := m.attain x y
    exact ⟨p,h,List.nil_subset _⟩
  | cons a l ih =>
    obtain ⟨p,h⟩ := m.attain x a
    obtain ⟨q,k,t⟩ := ih a
    refine ⟨p.append q,by rw [append_cost,h,k,via],?_⟩
    intro v u
    rcases List.mem_cons.mp u with rfl|b
    · exact (Chain.mem_append ..).mpr (.inl p.end_mem)
    exact (Chain.mem_append ..).mpr (.inr (t b))

theorem Closure.to_route (m : Closure G w d) (h : Visits x l) :
    ∃ p : G.Walk x x, Route p ∧ p.pathWeight w = via d x l x := by
  obtain ⟨p,e,b⟩ := m.expand x x l
  refine ⟨p,fun v => ?_,e⟩
  rcases List.mem_cons.mp (h.2 v) with rfl|t
  · exact p.start_mem
  exact b t

variable [IsOrderedCancelAddMonoid W]

theorem via_lower (self : ∀ a, d a a = 0)
    (low : ∀ e a b, R e a b → d a b ≤ w e) (p : Chain R x y) :
    via d x p.interior y ≤ p.pathWeight w := by
  induction p with
  | nil a => exact (self a).le
  | @cons a b c e t p ih =>
    have eq : (p.cons e t).interior = p.vertices.dropLast := rfl
    rw [eq,Chain.weight_cons]
    cases p with
    | nil => simpa [Chain.pathWeight,Chain.edges,Chain.vertices,via] using low _ _ _ t
    | cons f q r =>
      rw [Chain.first_of_drop (r.cons f q) (Nat.succ_pos _),via]
      exact add_le_add (low _ _ _ t) ih

theorem shortcut_cost [DecidableEq V] (m : Distances d)
    (lo : ∀ e a b, R e a b → d a b ≤ w e) (p : Chain R x x) (u : Route p) :
    Visits x (shortcut x p.interior) ∧ via d x (shortcut x p.interior) x ≤ p.pathWeight w :=
  ⟨shortcut_visits ((covers_iff p).mp u),
    (m.shorten (shortcut_sublist _ _) _ _).trans (via_lower m.self lo p)⟩

theorem Closure.from_route [DecidableEq V] (m : Closure G w d) (pos : ∀ e, 0 ≤ w e)
    (p : G.Walk x x) (u : Route p) :
    Visits x (shortcut x p.interior) ∧ via d x (shortcut x p.interior) x ≤ p.pathWeight w :=
  shortcut_cost (m.distances pos) (fun _ _ _ t => m.edge t) p u

theorem Closure.best_of_route [DecidableEq V] (m : Closure G w d) (pos : ∀ e, 0 ≤ w e)
    {p : G.Walk x x} (h : BestRoute w p) :
    BestTour d x (shortcut x p.interior) ∧ via d x (shortcut x p.interior) x = p.pathWeight w := by
  obtain ⟨u,c⟩ := m.from_route pos p h.1
  have b (y : V) (r : List V) (s : Visits y r) : p.pathWeight w ≤ via d y r y := by
    obtain ⟨q,i,j⟩ := m.to_route s
    exact (h.2 y q i).trans_eq j
  exact ⟨⟨u,fun y r s => c.trans (b y r s)⟩,c.antisymm (b _ _ u)⟩

theorem Closure.route_of_best (m : Closure G w d) (pos : ∀ e, 0 ≤ w e) (h : BestTour d x l) :
    ∃ p : G.Walk x x, BestRoute w p ∧ p.pathWeight w = via d x l x := by
  classical
  obtain ⟨p,t,e⟩ := m.to_route h.1
  refine ⟨p,⟨t,fun y q u => ?_⟩,e⟩
  obtain ⟨a,b⟩ := m.from_route pos q u
  exact e.trans_le ((h.2 _ _ a).trans b)

theorem Closure.optimum_iff (m : Closure G w d) (pos : ∀ e, 0 ≤ w e) (a : W) :
    Problem G w a ↔ ∃ x l, BestTour d x l ∧ via d x l x = a := by
  classical
  constructor
  · rintro ⟨x,p,h,rfl⟩
    exact ⟨x,_,m.best_of_route pos h⟩
  rintro ⟨x,l,u,rfl⟩
  exact ⟨x,m.route_of_best pos u⟩

theorem optimum_exists [Fintype V] [Fintype E] (pos : ∀ e, 0 ≤ w e) (c : G.Connected) :
    ∃ a, Problem G w a := by
  obtain ⟨d,t⟩ := closure_exists pos c
  obtain ⟨x⟩ := G.vertices
  obtain ⟨l,b⟩ := best_exists d x
  exact ⟨_,x,t.route_of_best pos b⟩

end Xu.Salesman
