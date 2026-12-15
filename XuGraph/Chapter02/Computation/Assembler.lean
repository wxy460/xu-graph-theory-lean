import XuGraph.Chapter02.Computation.Language

namespace Xu.Complexity.Stack

open Function
variable {s t u : Store} {i j k n m : ℕ} {a b : Code} {v : Bool} {q : Option Bool → Bool}

inductive Op where
  | push (i : ℕ) (v : Bool) (next : ℕ)
  | pop (i next : ℕ)
  | choose (i : ℕ) (q : Option Bool → Bool) (left right : ℕ)

def Op.index : Op → ℕ
  | .push i .. | .pop i .. | .choose i .. => i

def Op.next {α : Type} (cfg : ℕ → Store → α) (s : Store) : Op → α
  | .push i v l => cfg l (put s i (v :: s i))
  | .pop i l => cfg l (put s i (s i).tail)
  | .choose i q l r => cfg (if q (s i).head? then l else r) s

def Code.size : Code → ℕ
  | .skip | .push .. | .pop .. => 1
  | .seq a b => a.size + b.size
  | .test _ _ a b => a.size + b.size + 1
  | .loop _ a => a.size + 1

def Code.asm : Code → ℕ → ℕ → List Op
  | .skip, _, r => [.choose 0 (fun _ => true) r r]
  | .push i v, _, r => [.push i v r]
  | .pop i, _, r => [.pop i r]
  | .seq a b, l, r => a.asm l (l + a.size) ++ b.asm (l + a.size) r
  | .test i q a b, l, r => .choose i q (l+1) (l+1+a.size) ::
      (a.asm (l+1) r ++ b.asm (l+1+a.size) r)
  | .loop i a, l, r => .choose i Option.isSome (l+1) r :: a.asm (l+1) l

@[simp] theorem Code.asm_length (a : Code) (l r : ℕ) : (a.asm l r).length = a.size := by
  induction a generalizing l r <;> simp [asm, size, *]

variable {α : Type} {step : α → Option α} {cfg : ℕ → Store → α}
  {p u₁ u₂ : List Op} {l r : ℕ} {op : Op}

def Loaded (step : α → Option α) (cfg : ℕ → Store → α) (l : ℕ) (p : List Op) :=
  ∀ ⦃k o⦄, p[k]? = some o → ∀ s, step (cfg (l+k) s) = some (o.next cfg s)

theorem Loaded.left (h : Loaded step cfg l (u₁ ++ u₂)) : Loaded step cfg l u₁ := by
  intro k o e
  apply h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e]

theorem Loaded.right (h : Loaded step cfg l (u₁ ++ u₂)) : Loaded step cfg (l+u₁.length) u₂ := by
  intro k o e s
  rw [Nat.add_assoc]
  exact h (by rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,e]) s

theorem Loaded.hd (h : Loaded step cfg l (op :: p)) (s : Store) :
    step (cfg l s) = some (op.next cfg s) := h (k := 0) (o := op) rfl s

theorem Loaded.tl (h : Loaded step cfg l (op :: p)) : Loaded step cfg (l+1) p := by
  intro k o e s
  rw [show l+1+k = l+(k+1) by omega]
  exact h (by simpa using e) s

def InSteps (step : α → Option α) (x y : α) (n : ℕ) :=
  (flip bind step)^[n] (some x) = some y

theorem InSteps.trans {x y z : α} (h : InSteps step x y n) (e : InSteps step y z m) :
    InSteps step x z (n+m) := by
  unfold InSteps at *
  rw [Nat.add_comm,iterate_add_apply,h,e]

theorem InSteps.first {x y z : α} (h : step x = some y) (e : InSteps step y z n) :
    InSteps step x z (n+1) := by
  rw [Nat.add_comm]
  exact InSteps.trans (n := 1) h e

theorem Eval.steps (w : Eval a s t n) (h : Loaded step cfg l (a.asm l r)) :
    InSteps step (cfg l s) (cfg r t) n := by
  induction w generalizing l r with
  | skip s => exact h.hd s
  | push s i v => exact h.hd s
  | pop s i => exact h.hd s
  | seq _ _ ha hb =>
    rw [Code.asm] at h
    have k := h.right
    rw [Code.asm_length] at k
    exact (ha h.left).trans (hb k)
  | @yes i q a b s t n hx _ ih =>
    rw [Code.asm] at h
    apply InSteps.first (h.hd s)
    simpa [Op.next,hx] using ih h.tl.left
  | @no i q a b s t n hx _ ih =>
    rw [Code.asm] at h
    have k := h.tl.right
    rw [Code.asm_length] at k
    apply InSteps.first (h.hd s)
    simpa [Op.next,hx] using ih k
  | @done i s a hx =>
    rw [Code.asm] at h
    have := h.hd s
    simp [Op.next,hx] at this
    exact this
  | @more i a s t u n m hx _ _ ih it =>
    have k := it h
    rw [Code.asm] at h
    apply InSteps.first (h.hd s)
    simpa [Op.next,hx] using (ih h.tl).trans k

end Xu.Complexity.Stack
