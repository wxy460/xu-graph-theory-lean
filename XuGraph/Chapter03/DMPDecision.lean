import XuGraph.Chapter03.DMPInitial

namespace Xu.DMP
open Set
variable {s : Stage} {p r : Route} {n m : ℕ} {b : Branch} {x y i : ℕ}

def pick (s : Stage) :=
  (s.branches.find? fun b => b.places.length == 1).or s.branches.head?

theorem has_pick (u : s.left ≠ []) : ∃ b, pick s = some b ∧ b ∈ s.branches ∧
    ((∃ d ∈ s.branches, d.places.length = 1) → b.places.length = 1) := by
  unfold pick
  cases m : s.branches.find? (fun b => b.places.length == 1) with
  | some b => exact ⟨_,rfl,List.mem_of_find?_eq_some m,fun _ => by simpa using List.find?_some m⟩
  | none =>
    obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil _ u
    obtain ⟨b,k,_⟩ := some_branch (s := s) h
    have n : ¬∃ d ∈ s.branches, d.places.length = 1 := by simpa using m
    have a : s.branches ≠ [] := fun e => by simp [e] at k
    clear k
    cases e : s.branches with
    | nil => contradiction
    | cons c l =>
      rw [e] at n
      exact ⟨c,rfl,List.mem_cons_self,fun g => (n g).elim⟩

theorem permit_ear (j : b ∈ s.branches) (w : s.obstruction = none)
    (k : (∃ d ∈ s.branches, d.places.length = 1) → b.places.length = 1)
    (a : i ∈ b.places) (d : Ear s.used (eds b.edges) x p y) :
    s.permit (arc x p y) i := by
  have t := part_tips (i := piece j) d
  rw [← pins_eq j] at t
  have h : ∀ b ∈ s.branches, b.places ≠ [] := by simpa [Stage.obstruction] using w
  have f : (s.branches.any fun b => b.places.length == 1) = false ∨ b.places.length = 1 := by
    by_cases e : ∃ d ∈ s.branches, d.places.length = 1
    · exact .inr (k e)
    exact .inl (by simpa using e)
  simp only [Stage.permit,simple,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',Bool.or_eq_true,List.any_eq_true,beq_iff_eq,List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨by simp [arc],chain_nodup d.simple⟩,d.simple⟩,?_⟩,?_⟩,b,j,⟨⟨⟨f,a⟩,t.1⟩,?_⟩,
    fun _ i => d.way i⟩
  · simpa [arc,Stage.used] using d.inner
  · simpa using h
  simpa only [arc,List.getLastD_cons,List.getLastD_concat] using t.2

variable [Nonempty (Fin n)] {E : Fin m → Fin n × Fin n}

theorem next_exists (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ)
    (a : Certificate (net E) s) (u : s.left ≠ []) (o : s.obstruction = none) :
    ∃ p i, s.next = some (p,i) ∧ s.permit p i := by
  obtain ⟨b,g,j,z⟩ := has_pick u
  obtain ⟨x,p,y,t,d⟩ := branch_path a w k j
  have h : ∀ b ∈ s.branches, b.places ≠ [] := by simpa [Stage.obstruction] using o
  obtain ⟨i,l,m⟩ : ∃ i l, b.places = i :: l := by
    cases e : b.places with
    | nil => exact (h b j e).elim
    | cons => exact ⟨_,_,rfl⟩
  have v := permit_ear (i := i) j o z (by simp [m]) d
  refine ⟨_,_,?_,v⟩
  unfold pick at g
  simp [Stage.next,g,m,t,v]

theorem drive_terminates (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ)
    (a : Certificate (net E) s) (u : s.left.length ≤ i) : (s.drive i).1 ≠ .invalid := by
  induction i generalizing s with
  | zero =>
    have h : s.left = [] := List.length_eq_zero_iff.mp (by omega)
    rw [Stage.drive.eq_def];simp [h]
  | succ i ih =>
    rw [Stage.drive.eq_def]
    split
    · simp
    split
    · simp
    rename_i j z
    obtain ⟨p,n,v,m⟩ := next_exists w k a (by simpa using j) (by simpa using z)
    obtain ⟨d⟩ := is_insertion m
    have := decreases m
    rw [v]
    exact ih (d.certificate a) (by omega)

theorem automatic (hn : 3 ≤ n) (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ) :
    (solve (edgeList E)).1 ≠ .invalid ∧
    ((solve (edgeList E)).1 = .embedded ↔ (Grid.graph E).Planar) := by
  obtain ⟨r,s,i,j⟩ := initial_valid hn w k
  have q : solve (edgeList E) = s.drive (edgeList E).length := by simp [solve,i,solveFrom,j]
  rw [q]
  have u := drive_terminates w k (run_certificate j (q := []) (t := s) rfl) (start_facts j).2.2
  obtain ⟨t,r1,r2,r3,_⟩ := drive_valid s (edgeList E).length
  refine ⟨u,fun m => completion_planar w hn k j r1 (r2 m),fun m => ?_⟩
  cases h : (s.drive (edgeList E).length).1 with
  | embedded => rfl
  | invalid => contradiction
  | blocked => exact (blocked_nonplanar w hn k j r1 (r3 h) m).elim

theorem correct (E : Fin m → Fin n × Fin n) : Correct E := by
  intro hn w k
  refine ⟨automatic hn w k,?_⟩
  intro r s t q a b
  refine ⟨completion_planar w hn k a b,blocked_nonplanar w hn k a b,fun u o => ?_⟩
  obtain ⟨p,i,_,h⟩ := next_exists w k (run_certificate a b) u o
  exact ⟨p,i,h⟩

theorem terminal_correct (hn : 3 ≤ n) (w : (Grid.graph E).Simple)
    (k : (Grid.graph E).Robust univ) {q : List Move} {t : Stage}
    (a : start (edgeList E) r = some s) (b : s.run q = some t)
    (stop : ∀ p i, ¬t.permit p i) :
    (t.left = [] ↔ (Grid.graph E).Planar) ∧
    (t.obstruction.isSome ↔ (Grid.graph E).Nonplanar) := by
  have v : t.left = [] ∨ t.obstruction.isSome := by
    by_cases h : t.left = []
    · exact .inl h
    cases o : t.obstruction with
    | none =>
      obtain ⟨p,i,_,m⟩ := next_exists w k (run_certificate a b) h o
      exact (stop p i m).elim
    | some => exact .inr rfl
  have u := completion_planar w hn k a b
  have c := blocked_nonplanar w hn k a b
  exact ⟨⟨u,fun h => v.resolve_right (fun m => c m h)⟩,c,
    fun h => v.resolve_left (fun m => h (u m))⟩

theorem exact_steps (hn : 3 ≤ n) (w : (Grid.graph E).Simple)
    (k : (Grid.graph E).Robust univ) {q : List Move} {t : Stage}
    (a : start (edgeList E) r = some s) (b : s.run q = some t) (endState : t.left = []) :
    q.length + n = m ∧ t.faces.length = q.length + 2 := by
  have h := run_certificate a b
  have j : t.rest = ∅ := by ext;simp [Stage.rest,eds,endState]
  have g := h.balance
  rw [all_vertices h j k hn,ncard_range_of_injective Fin.val_injective,net_size w,j] at g
  have i := faces_after b
  have r1 : s.faces.length = 2 := by rw [(start_facts a).1];rfl
  simp at g
  omega

end Xu.DMP
