import XuGraph.Chapter02.Computation.Assembler

namespace Xu.Complexity.Stack

open Function Turing Turing.TM2
variable {p : List Op} {i k n : ℕ} {w : Word} {s t : Store} {a : Code}

def space (p : List Op) := (p.map Op.index).sum + 1

def slot (p : List Op) (i : ℕ) : Fin (space p + 1) :=
  ⟨min i (space p), Nat.lt_succ_of_le (min_le_right _ _)⟩

def label (p : List Op) (i : ℕ) : Fin (p.length + 1) :=
  ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩

abbrev Instr (p : List Op) :=
  Stmt (fun _ : Fin (space p + 1) => Bool) (Fin (p.length + 1)) Bool

def jump (p : List Op) (next : ℕ) : Instr p := .load (fun _ => false) (.goto (fun _ => label p next))

def emit (p : List Op) : Option Op → Instr p
  | none => .halt
  | some (.push j b l) => .push (slot p j) (fun _ => b) (jump p l)
  | some (.pop j l) => .pop (slot p j) (fun _ _ => false) (jump p l)
  | some (.choose j q l r) => .peek (slot p j) (fun _ v => q v)
      (.branch id (jump p l) (jump p r))

def machine (p : List Op) : FinTM2 where
  K := Fin (space p + 1)
  k₀ := slot p 0
  k₁ := slot p 1
  Γ _ := Bool
  Λ := Fin (p.length + 1)
  main := label p 0
  σ := Bool
  initialState := false
  m l := emit p p[l.val]?

def view (p : List Op) (s : Store) (j : Fin (space p + 1)) := s j.val

def state (p : List Op) (i : ℕ) (s : Store) : (machine p).Cfg :=
  ⟨some (label p i), false, view p s⟩

theorem view_put (h : i ≤ space p) (s : Store) (w : Word) :
    update (view p s) (slot p i) w = view p (put s i w) := by
  ext j : 1
  simp [update_apply,view,put,Fin.ext_iff,slot,Nat.min_eq_left h]

theorem view_at (h : i ≤ space p) (s : Store) : view p s (slot p i) = s i := by
  simp [view,slot,Nat.min_eq_left h]

theorem compiled (p : List Op) : Loaded (machine p).step (state p) 0 p := by
  intro k o hk s
  have u : o.index ≤ space p :=
    (List.le_sum_of_mem (List.mem_map.mpr ⟨o,List.mem_of_getElem? hk,rfl⟩)).trans (Nat.le_succ _)
  rw [Nat.zero_add]
  have e : p[(label p k).val]? = some o := by
    simp [label,Nat.min_eq_left (List.getElem?_eq_some_iff.mp hk).choose.le,hk]
  change some (stepAux (emit p p[(label p k).val]?) false (view p s)) = _
  rw [e]
  cases o with
  | push j b l =>
    change j ≤ space p at u
    simp only [emit,stepAux,view_at u,view_put u,jump]
    rfl
  | pop j l =>
    change j ≤ space p at u
    simp only [emit,stepAux,view_at u,view_put u,jump]
    rfl
  | choose j q l r =>
    change j ≤ space p at u
    simp only [emit,stepAux,view_at u,id_eq,Op.next]
    cases q (s j).head? <;> rfl

def single (i : ℕ) (w : Word) : Store := put (fun _ => []) i w

theorem single_view (h : i ≤ space p) (w : Word) (j : Fin (space p + 1)) :
    (if j = slot p i then w else []) = view p (single i w) j := by
  simp [view,single,put,update_apply,Fin.ext_iff,slot,Nat.min_eq_left h]

theorem start_state (p : List Op) (w : Word) :
    initList (machine p) w = state p 0 (single 0 w) := by
  have h : (fun j : Fin (space p + 1) =>
      if j = slot p 0 then w else []) = view p (single 0 w) := by
    funext j
    simpa using single_view (p := p) (i := 0) (Nat.zero_le _) w j
  unfold initList state
  congr 1

theorem stop_state (p : List Op) (w : Word) :
    (machine p).step (state p p.length (single 1 w)) = some (haltList (machine p) w) := by
  have e : p[(label p p.length).val]? = none := by simp [label]
  change some (stepAux (emit p p[(label p p.length).val]?) false _) = _
  rw [e]
  have h : view p (single 1 w) = (fun j : Fin (space p + 1) =>
      if j = slot p 1 then w else []) := funext fun j =>
        (single_view (i := 1) (by unfold space;omega) w j).symm
  rw [h]
  simp only [emit,stepAux,haltList]
  rfl

def program (a : Code) := a.asm 0 a.size

theorem Runs.machine_steps {x y : Word} (r : Runs a (single 0 x) (single 1 y) n) :
    ∃ m ≤ n+1, InSteps (machine (program a)).step
      (initList (machine (program a)) x) (haltList (machine (program a)) y) m := by
  obtain ⟨m,hm,h⟩ := r
  rw [start_state]
  have he := h.steps (l := 0) (r := a.size) (compiled (program a))
  refine ⟨m+1,Nat.succ_le_succ hm,he.trans (m := 1) ?_⟩
  have ht := stop_state (program a) y
  rw [show (program a).length = a.size from Code.asm_length ..] at ht
  exact ht

theorem polynomial {f : Word → Word} (a : Code) (q : Polynomial ℕ)
    (h : ∀ x, Runs a (single 0 x) (single 1 (f x)) (q.eval x.length)) :
    PolyTime f := by
  let aux : TM2ComputableAux Bool Bool :=
    ⟨machine (program a),Equiv.refl Bool,Equiv.refl Bool⟩
  let tm : TM2ComputableInPolyTime id id f := {
    toTM2ComputableAux := aux
    time := q + 1
    outputsFun := fun x => by
      have b := (h x).machine_steps
      let y := Classical.choose b
      have hy := Classical.choose_spec b
      change TM2OutputsInTime (machine (program a)) (List.map id x)
        (some (List.map id (f x))) ((q+1).eval x.length)
      rw [List.map_id,List.map_id,Polynomial.eval_add,Polynomial.eval_one]
      exact ⟨⟨y,hy.2⟩,hy.1⟩ }
  exact .machine tm (fun _ => inferInstanceAs (Finite Bool))

end Xu.Complexity.Stack
