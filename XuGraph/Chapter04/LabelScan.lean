import XuGraph.Chapter04.LabelQueue

namespace Xu.LabelQueue
variable {V E : Type*} {s u : V} {e : E} {D : DGraph V E} {ok : E → Bool}
  {Q R : LabelQueue V E}

def takeFront (Q : LabelQueue V E) (u : V) : LabelQueue V E :=
  ⟨Q.scanned ++ [u],Q.pending.tail,Q.trace⟩

theorem AtFront.entries_eq (p : Q.AtFront u) : (Q.takeFront u).entries = Q.entries := by
  obtain ⟨l,m⟩ := p
  simp [entries,takeFront,m]

theorem AtFront.later (p : Q.AtFront u) : Q.Later (Q.takeFront u) :=
  fun _ i => ⟨p.entries_eq.symm ▸ i,rfl⟩

theorem Valid.take_front (h : Valid D ok s Q) (p : Q.AtFront u)
    (closed : ∀ a, D.tail a = u → ok a = true → Relaxed D Q a) :
    Valid D ok s (Q.takeFront u) := by
  have r := p.entries_eq
  refine ⟨r.symm ▸ h.unique,r.symm ▸ h.start,h.empty,?_,?_,?_,?_,?_⟩
  · intro v m
    rw [r] at m
    obtain ⟨q,i,g,b,l⟩ := h.path v m
    exact ⟨q,i,g,b,fun x a => r.symm ▸ l x a⟩
  · intro v m b L eq
    rw [r] at m
    obtain ⟨j,w,l⟩ := h.parent v m b L eq
    exact ⟨j,r.symm ▸ w,l⟩
  · intro a m b
    have j : D.tail a ∈ Q.scanned ∨ D.tail a = u := by simpa [takeFront] using m
    have k := j.elim (fun i => h.scanned _ i b) (fun i => closed _ i b)
    exact ⟨r.symm ▸ k.1,k.2⟩
  · intro v m w n
    rw [r] at m
    exact h.early v m w (List.mem_of_mem_tail n)
  obtain ⟨t,a⟩ := p
  have z := h.fifo
  rw [a,List.pairwise_cons] at z
  change Q.pending.tail.Pairwise (fun x y => Q.level x ≤ Q.level y)
  rw [a]
  exact z.2

def Covers (D : DGraph V E) (out : V → List E) := ∀ e, e ∈ out (D.tail e)

variable [DecidableEq V]

def examine (D : DGraph V E) (ok : E → Bool) (u : V) (Q : LabelQueue V E) (a : E) :=
  if D.tail a = u ∧ ok a = true ∧ D.head a ∉ Q.entries then Q.push D a else Q

def visit (D : DGraph V E) (ok : E → Bool) (out : V → List E)
    (Q : LabelQueue V E) (u : V) :=
  ((out u).foldl (examine D ok u) Q).takeFront u

theorem Valid.examine_one (h : Valid D ok s Q) (p : Q.AtFront u) (e : E) :
    let R := examine D ok u Q e
    Valid D ok s R ∧ Q.Later R ∧ R.AtFront u ∧ R.scanned = Q.scanned ∧
      (D.tail e = u → ok e = true → Relaxed D R e) := by
  dsimp only [examine]
  split
  · rename_i w
    have l := push_later w.2.2
    have f : Q.AtFront (D.tail e) := w.1.symm ▸ p
    refine ⟨h.push f w.2.1 w.2.2,l,?_,rfl,fun _ _ => ⟨?_,?_⟩⟩
    · obtain ⟨r,a⟩ := p
      exact ⟨r ++ [D.head e],by simp [LabelQueue.push,a]⟩
    · simp [push_entries]
    rw [level_push,l.level_eq (queued f.mem)]
  rename_i w
  refine ⟨h,Later.refl _,p,rfl,fun a b => ?_⟩
  have m := by_contra fun n => w ⟨a,b,n⟩
  exact ⟨m,h.early _ m _ (a.symm ▸ p.mem)⟩

theorem Valid.examine_all (h : Valid D ok s Q) (p : Q.AtFront u) (L : List E) :
    let R := L.foldl (examine D ok u) Q
    Valid D ok s R ∧ Q.Later R ∧ R.AtFront u ∧ R.scanned = Q.scanned ∧
      (∀ e ∈ L, D.tail e = u → ok e = true → Relaxed D R e) := by
  induction L generalizing Q with
  | nil => exact ⟨h,Later.refl _,p,rfl,by simp⟩
  | cons e L ih =>
    obtain ⟨v,l,f,q,t⟩ := h.examine_one p e
    obtain ⟨v',l',f',q',t'⟩ := ih v f
    refine ⟨v',l.trans l',f',q'.trans q,fun b i m k => ?_⟩
    rcases List.mem_cons.mp i with rfl|j
    · exact (t m k).later l' (queued (m.symm ▸ f.mem))
    exact t' _ j m k

theorem Valid.visit_one {out : V → List E} (h : Valid D ok s Q) (p : Q.AtFront u)
    (c : Covers D out) :
    let R := visit D ok out Q u
    Valid D ok s R ∧ Q.Later R ∧ R.scanned = Q.scanned ++ [u] := by
  obtain ⟨v,l,f,q,t⟩ := h.examine_all p (out u)
  refine ⟨v.take_front f (fun b i k => t _ (i ▸ c b) i k),l.trans f.later,?_⟩
  simp only [visit,takeFront,q]

end Xu.LabelQueue
