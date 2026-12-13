import XuGraph.Chapter05.SearchFrame

namespace Xu.Hungarian
open Sum
open scoped symmDiff

structure Outcome (X Y E : Type*) where
  state : Frame X Y E
  path : Option (List E)
  past : List (Finset X × Finset Y)

variable {X Y E : Type*} {M : Finset E} {A : List E} {U : Finset X}
  {D : Frame X Y E} {e f : E} {O : Outcome X Y E} {L : E → X} {R : E → Y}

def record (D : Frame X Y E) (O : Outcome X Y E) :=
  { O with past := (D.S,D.T) :: O.past }

section
variable [DecidableEq X] [DecidableEq Y] [DecidableEq E]
  (L : E → X) (R : E → Y) (A : List E) (M : Finset E)

def frontier (D : Frame X Y E) :=
  A.find? (fun e => decide (L e ∈ D.S ∧ R e ∉ D.T))

def mate (e : E) := A.find? (fun f => decide (f ∈ M ∧ R f = R e))

def search : ℕ → Frame X Y E → Outcome X Y E
  | 0,D => ⟨D,none,[]⟩
  | n+1,D =>
    match frontier L R A D with
    | none => ⟨D,none,[]⟩
    | some e =>
      match mate R A M e with
      | none => ⟨D,some (e :: D.track (L e)),[]⟩
      | some f => record D (search n (extend L R D e f))

inductive Trace : Frame X Y E → Outcome X Y E → Prop
  | stop {D} (h : Closed L R A D) : Trace D ⟨D,none,[]⟩
  | grow {D e} (a : e ∈ A) (h : Across L R D e)
      (u : ∀ f ∈ M, R f ≠ R e) : Trace D ⟨D,some (e :: D.track (L e)),[]⟩
  | more {D e f O} (a : e ∈ A) (h : Across L R D e) (m : f ∈ M) (j : R f = R e)
      (t : Trace (extend L R D e f) O) : Trace D (record D O)

end

section
variable [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty Y]

omit [DecidableEq X] [DecidableEq E] in
theorem Valid.small (v : Valid L R A M U D) : D.T.card ≤ A.length := by
  apply le_trans _ (List.toFinset_card_le (A.map R) |>.trans (by simp))
  apply Finset.card_le_card
  intro y i
  obtain ⟨f,m,j⟩ := v.right _ i
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,v.used _ m,j⟩)

theorem search_trace {n} (v : Valid L R A M U D) (c : A.length < n + D.T.card) :
    Trace L R A M D (search L R A M n D) := by
  induction n generalizing D with
  | zero => have := v.small;omega
  | succ n ih =>
    rw [search]
    cases w : frontier L R A D with
    | none =>
      refine Trace.stop ?_
      intro e a l
      by_contra h
      exact List.find?_eq_none.mp w e a (decide_eq_true ⟨l,h⟩)
    | some e =>
      have a : e ∈ A := List.mem_of_find?_eq_some w
      have q := List.find?_some w
      have h : L e ∈ D.S ∧ R e ∉ D.T := of_decide_eq_true q
      simp only
      cases k : mate R A M e with
      | none =>
        exact Trace.grow a h (fun f m j =>
          List.find?_eq_none.mp k f (v.used _ m) (decide_eq_true ⟨m,j⟩))
      | some f =>
        have b := List.find?_some k
        obtain ⟨m,j⟩ := of_decide_eq_true b
        refine Trace.more a h m j (ih (v.step h a m j) ?_)
        simp only [extend,Finset.card_insert_of_notMem h.2]
        omega

omit [Nonempty Y] [DecidableEq E] in
theorem Trace.depth (t : Trace L R A M D O) :
    O.state.T.card = D.T.card + O.past.length := by
  induction t with
  | stop | grow => simp
  | more a h m j _ ih =>
    simp [extend,Finset.card_insert_of_notMem h.2] at ih
    simp only [record,List.length_cons]
    omega

omit [Nonempty Y] [DecidableEq E] in
theorem Trace.blocked (t : Trace L R A M D O) (h : O.path = none) :
    Closed L R A O.state ∧ (Closed L R A D ∨ D.T.card < O.state.T.card) := by
  induction t with
  | stop w => exact ⟨w,.inl w⟩
  | grow => contradiction
  | more a w _ _ t ih =>
    have u := t.depth
    simp only [extend,Finset.card_insert_of_notMem w.2] at u
    exact ⟨(ih h).1,.inr (by simp only [record];omega)⟩

omit [DecidableEq E] in
theorem Trace.valid (t : Trace L R A M D O) (v : Valid L R A M U D) :
    Valid L R A M U O.state := by
  induction t with
  | stop | grow => exact v
  | more a h m j _ ih => exact ih (v.step h a m j)

omit [DecidableEq E] in
theorem Trace.augment {P : List E} (t : Trace L R A M D O)
    (v : Valid L R A M U D) (h : O.path = some P) :
    ∃ r ∈ U, ∃ y, ∃ p : (Ports.graph L R).Walk (inr y) (inl r),
      (Ports.graph L R).Augmenting M p ∧ p.edges = P ∧ ∀ e ∈ P, e ∈ A := by
  induction t with
  | stop => contradiction
  | @grow D e a k u =>
    obtain ⟨r,b,i,p,j,s,g,_,c⟩ := v.edge k a
    have z : p.edges = P := j.trans (Option.some.inj h)
    refine ⟨_,b,_,p,⟨⟨p.simple_path (ends := (Ports.graph L R).ends)
      (fun _ _ _ d => d) s,_,_,g⟩,by simp,?_,i⟩,z,z ▸ c⟩
    rintro ⟨f,m,j⟩
    simp [UGraph.Inc,Ports.graph] at j
    exact u f m j.symm
  | more a k m j _ ih => exact ih (v.step k a m j) h

def change (M : Finset E) (P : List E) := M ∆ P.toFinset

omit [DecidableEq X] [DecidableEq Y] in
theorem change_eq {x y} (p : (Ports.graph L R).Walk x y) :
    (↑(change M p.edges) : Set E) = UGraph.switched M p := by
  rw [change,Finset.coe_symmDiff,UGraph.switched]
  congr 1
  ext
  simp [Chain.mem_edgeSupport]

theorem Trace.increase [Finite E] {P : List E} (t : Trace L R A M D O)
    (v : Valid L R A M U D) (h : O.path = some P) :
    (Ports.graph L R).FreeEdges (change M P) ∧ (change M P).card = M.card + 1 ∧
      ∀ e ∈ change M P, e ∈ A := by
  obtain ⟨r,_,y,p,g,rfl,u⟩ := t.augment v h
  have l : (Ports.graph L R).Loopless := by intro e;simp [UGraph.Loop,Ports.graph]
  obtain ⟨m,j,_⟩ := g.increase l v.free
  rw [← change_eq p] at m j
  rw [Set.ncard_coe_finset,Set.ncard_coe_finset] at j
  refine ⟨m.free,j,fun e i => ?_⟩
  simp only [change,Finset.mem_symmDiff,List.mem_toFinset] at i
  exact i.elim (fun q => v.used e q.1) (fun q => u e q.1)

end
end Xu.Hungarian
