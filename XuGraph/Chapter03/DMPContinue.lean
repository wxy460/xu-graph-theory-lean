import XuGraph.Chapter03.DMPInvariant

namespace Xu.DMP
open Set
variable {s t : Stage} {r p : Route} {n : ℕ} {e : Edge} {g : Set Edge}
  {L : List Edge} {m : List Move}

def normal (e : Edge) := edge e.1 e.2
def graphSet (L : List Edge) := eds (L.map normal)
def firstStage (L : List Edge) (r : Route) : Stage :=
  ⟨[r,r.reverse],(L.map normal).filter (fun e => !(border r).contains e)⟩

theorem graph_order (L : List Edge) : ∀ e ∈ graphSet L, e.1 ≤ e.2 := by
  intro e i
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp i
  simp [normal,edge]

theorem first_pool : (firstStage L r).pool = {r,r.reverse} := by
  ext;simp [firstStage,Stage.pool,routes]
theorem first_used : (firstStage L r).used = nodes r := by
  ext;simp [firstStage,Stage.used]
theorem first_rest : (firstStage L r).rest = graphSet L \ rim r := by
  ext;simp [firstStage,Stage.rest,graphSet,eds,rim]

theorem start_facts (h : start L r = some s) :
    s = firstStage L r ∧ Ring (graphSet L) r ∧ s.left.length ≤ L.length := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq,simple,List.all_eq_true,
    List.contains_iff_mem] at h
  split at h
  · rename_i w
    obtain ⟨⟨⟨⟨⟨k,a⟩,v⟩,_⟩,_⟩,b⟩ := w
    cases h
    exact ⟨rfl,⟨k,a,v,fun e m => b e m⟩,by
      simpa using List.length_filter_le (fun e => !(border r).contains e) (L.map normal)⟩
  contradiction

theorem start_valid (a : Ring (graphSet L) r) : Valid (graphSet L) (firstStage L r) := by
  constructor
  · simp [firstStage,a.different]
  · rw [first_pool]
    rintro r1 (rfl|rfl)
    · exact a
    exact a.rev
  · rw [first_rest];exact diff_subset
  · rw [first_pool,first_rest]
    have k : Disjoint (rim r) (graphSet L \ rim r) :=
      Set.disjoint_right.mpr fun _ h => h.2
    rintro r1 (rfl|rfl)
    · exact k
    rw [rim_reverse];exact k
  rw [first_pool];exact Frame.two (Agreement.rev a.simple)

theorem run_induction (P : Stage → Prop) (h : s.run m = some t) (a : P s)
    (step : ∀ s p n, Insertion s p n → P s → P (s.insert p n)) : P t := by
  induction m generalizing s with
  | nil => simp [Stage.run] at h;exact h ▸ a
  | cons m l ih =>
    obtain ⟨p,n⟩ := m
    rw [Stage.run] at h
    split at h
    · rename_i e
      obtain ⟨d⟩ := is_insertion e
      exact ih h (step s p n d a)
    contradiction

theorem Valid.run (a : Valid g s) (h : s.run m = some t) : Valid g t :=
  run_induction _ h a fun _ _ _ d w => d.keeps_valid w

theorem Feasible.open_faces (h : Feasible s.pool s.used s.rest) : s.obstruction = none := by
  obtain ⟨φ,f⟩ := h
  refine List.find?_eq_none.mpr ?_
  intro b u k
  obtain ⟨i,m⟩ := List.mem_iff_getElem?.mp (f.mem (piece u))
  have j := (place_iff u).mpr ⟨_,m,f.sits _⟩
  simp at k
  simp [k] at j

theorem Surface.all_choices (S : Surface (graphSet L))
    (a : start L r = some s) (h : s.run m = some t) :
    Valid (graphSet L) t ∧ Feasible t.pool t.used t.rest := by
  obtain ⟨rfl,k,_⟩ := start_facts a
  refine run_induction (fun s => Valid (graphSet L) s ∧ Feasible s.pool s.used s.rest)
    h ⟨start_valid k,?_⟩ (fun _ _ _ d w => ⟨d.keeps_valid w.1,d.feasible S (graph_order L) w.1 w.2⟩)
  rw [first_pool,first_used,first_rest]
  exact S.beginning (graph_order L) k

theorem Surface.no_obstruction (S : Surface (graphSet L))
    (a : start L r = some s) (h : s.run m = some t) : t.obstruction = none :=
  (S.all_choices a h).2.open_faces

end Xu.DMP
