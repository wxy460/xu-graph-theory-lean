import XuGraph.Chapter04.LabelScan

namespace Xu.LabelQueue
variable {V E : Type*} {s u v : V} {D : DGraph V E} {ok : E → Bool}
  {Q : LabelQueue V E} {out : V → List E} [Fintype V]

theorem Valid.level_lt (h : Valid D ok s Q) (a : v ∈ Q.entries) :
    Q.level v < Fintype.card V := by
  obtain ⟨p,t,_,d,_⟩ := h.path v a
  have m := List.Nodup.length_le_card t
  rw [p.length_vertices] at m
  rwa [level,← d,List.length_reverse]

omit [Fintype V] in
theorem Valid.exact (h : Valid D ok s Q) (a : Q.pending = []) (v : V) :
    v ∈ Q.entries ↔ D.Via (fun e => ok e = true) s v := by
  refine ⟨fun l => ?_,fun r => ?_⟩
  · obtain ⟨p,_,d,_⟩ := h.path v l
    exact (D.via_walk _).mpr ⟨p,d⟩
  induction r with
  | refl => exact h.start
  | @tail x y _ t ih =>
    obtain ⟨e,i,w⟩ := t
    have m : D.tail e ∈ Q.scanned := by simpa [DGraph.tail,w,entries,a] using
      (show (D.ends e).1 ∈ Q.entries by simpa [w] using ih)
    have n := (h.scanned e m i).1
    simpa [DGraph.head,w] using n

variable [DecidableEq V]

def search (D : DGraph V E) (ok : E → Bool) (out : V → List E)
    (stop : LabelQueue V E → Bool) : ℕ → LabelQueue V E → LabelQueue V E
  | 0, Q => Q
  | n+1, Q =>
    if stop Q then Q else
    match Q.pending with
    | [] => Q
    | u :: _ => search D ok out stop n (visit D ok out Q u)

theorem Valid.run (h : Valid D ok s Q) (c : Covers D out) (stop : LabelQueue V E → Bool)
    (n : ℕ) (cap : Fintype.card V ≤ Q.scanned.length + n) :
    let R := search D ok out stop n Q
    Valid D ok s R ∧ Q.Later R ∧ (stop R = true ∨ R.pending = []) := by
  induction n generalizing Q with
  | zero =>
    have l := h.unique.length_le_card
    rw [entries,List.length_append] at l
    exact ⟨h,Later.refl _,.inr (List.length_eq_zero_iff.mp (by rw [search];omega))⟩
  | succ n ih =>
    rw [search]
    split
    · rename_i a
      exact ⟨h,Later.refl _,.inl a⟩
    cases m : Q.pending with
    | nil => exact ⟨h,Later.refl _,.inr m⟩
    | cons u l =>
      obtain ⟨v,g,w⟩ := h.visit_one ⟨_,m⟩ c
      obtain ⟨j,a,b⟩ := ih v (by rw [w,List.length_append];simp;omega)
      exact ⟨j,g.trans a,b⟩

def distanceLabel (Q : LabelQueue V E) (u : V) :=
  if u ∈ Q.entries then Q.level u else Fintype.card V

theorem Valid.compatible (h : Valid D ok s Q) (a : Q.pending = []) (e : E) (p : ok e = true) :
    Q.distanceLabel (D.head e) ≤ Q.distanceLabel (D.tail e) + 1 := by
  by_cases m : D.tail e ∈ Q.entries
  · have j := h.scanned e (by simpa [entries,a] using m) p
    simpa [distanceLabel,m,j.1] using j.2
  rw [distanceLabel,distanceLabel,if_neg m]
  split
  · rename_i i
    exact le_trans (h.level_lt i).le (Nat.le_succ _)
  exact Nat.le_succ _

theorem Valid.potential (h : Valid D ok s Q) (c : Covers D out) :
    ∃ d : V → ℕ, d s = 0 ∧ (∀ e, ok e = true → d (D.head e) ≤ d (D.tail e) + 1) ∧
      ∀ v ∈ Q.entries, d v = Q.level v := by
  obtain ⟨r,l,w⟩ := h.run c (fun _ => false) (Fintype.card V) (Nat.le_add_left _ _)
  have eq := w.resolve_left Bool.false_ne_true
  have u (v : V) (i : v ∈ Q.entries) :
      (search D ok out (fun _ => false) (Fintype.card V) Q).distanceLabel v = Q.level v := by
    rw [distanceLabel,if_pos (l v i).1,l.level_eq i]
  refine ⟨_,(u _ h.start).trans ?_,r.compatible eq,u⟩
  simp [level,h.empty]

def seek (D : DGraph V E) (ok : E → Bool) (out : V → List E) (s t : V) :=
  search D ok out (fun Q => decide (t ∈ Q.entries)) (Fintype.card V) (initial s)

theorem seek_spec (c : Covers D out) (ok : E → Bool) (s t : V) :
    let Q := seek D ok out s t
    Valid D ok s Q ∧ (t ∈ Q.entries ∨ Q.pending = []) := by
  obtain ⟨h,_,q⟩ := (initial_valid D ok s).run c (fun Q => decide (t ∈ Q.entries))
    (Fintype.card V) (by simp [initial])
  exact ⟨h,q.imp of_decide_eq_true id⟩

end Xu.LabelQueue
