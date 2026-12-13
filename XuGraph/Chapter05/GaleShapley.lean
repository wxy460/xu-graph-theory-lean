import XuGraph.Chapter05.Proposals

namespace Xu.Assignment.Deferred

open Finset
variable {n : ℕ} {W : Type*} [LinearOrder W]
variable {l r : Board n W} {A M : Finset (Edge n)} {e : Edge n}

structure Outcome (n : ℕ) where
  held : Finset (Edge n)
  steps : List (Edge n × Finset (Edge n))

def run (l r : Board n W) (A M : Finset (Edge n)) : ℕ → Outcome n
  | 0 => ⟨M,[]⟩
  | k+1 => match propose l A M with
    | none => ⟨M,[]⟩
    | some e =>
      let N := respond r M e
      let z := run l r (insert e A) N k
      ⟨z.held,(e,N) :: z.steps⟩

def galeShapley (l r : Board n W) := run l r ∅ ∅ (n*n)

def Finished (l r : Board n W) (M : Finset (Edge n)) :=
  ∃ p, Stable l r p ∧ M = diagonal p

variable [NeZero n]

theorem Valid.done (h : Valid l r A M) (u : propose l A M = none) :
    Perfect M := by
  rw [perfect_iff]
  refine ⟨h.free,?_⟩
  have c : (M.image Prod.fst).card = M.card :=
    card_image_of_injOn ((Ports.free _ _ _).mp h.free).1
  have b : M.card ≤ n := by
    simpa [c] using (card_le_univ (M.image Prod.fst))
  apply le_antisymm b
  by_contra! lt
  obtain ⟨x,_,a⟩ := exists_mem_notMem_of_card_lt_card
    (show (M.image Prod.fst).card < univ.card by simpa [c] using lt)
  obtain ⟨y,_,d⟩ := exists_mem_notMem_of_card_lt_card
    (show (M.image Prod.snd).card < univ.card from card_image_le.trans_lt
      (by simpa using lt))
  have v : (x,y) ∉ A := by
    intro p
    obtain ⟨f,m,q,_⟩ := h.right _ p
    exact d (mem_image.mpr ⟨f,m,q⟩)
  have t : (x,y) ∈ options A M := option_mem.mpr ⟨v,a⟩
  rw [List.argmax_eq_none.mp u] at t
  exact List.not_mem_nil t

theorem Valid.stability (h : Valid l r A M) (d : Perfect M) :
    Finished l r M := by
  obtain ⟨p,t,eq⟩ := d.rep
  refine ⟨p,⟨t,?_⟩,eq⟩
  subst M
  intro x z b
  by_cases a : (x,p z) ∈ A
  · obtain ⟨⟨i,j⟩,m,v,u⟩ := h.right _ a
    change j = p z at v
    have w : p i = j := mem_diagonal.mp m
    have q : i = z := t.1 (w.trans v)
    subst i j
    exact b.2.not_ge u
  have w : (x,p x) ∈ A := h.tried (mem_diagonal.mpr rfl)
  exact b.1.not_ge (h.left _ w _ a)

theorem Valid.completion (h : Valid l r A M) (u : propose l A M = none) :
    Finished l r M := h.stability (h.done u)

theorem run_correct {k : ℕ} (h : Valid l r A M) (fuel : n*n ≤ A.card + k) :
    Finished l r (run l r A M k).held ∧ (run l r A M k).steps.length ≤ k := by
  induction k generalizing A M with
  | zero =>
    have u : propose l A M = none := by
      cases q : propose l A M with
      | none => rfl
      | some e =>
        have a := card_lt_univ_of_notMem (proposed q).1
        simp only [Edge,Fintype.card_prod,Fintype.card_fin] at a
        omega
    exact ⟨h.completion u,le_rfl⟩
  | succ k ih =>
    cases u : propose l A M with
    | none => simp [run,u,h.completion u]
    | some e =>
      have b := ih (h.step u) (by rw [card_insert_of_notMem (proposed u).1];omega)
      simpa [run,u] using b

theorem correct (l r : Board n W) :
    Finished l r (galeShapley l r).held ∧ (galeShapley l r).steps.length ≤ n*n :=
  run_correct (initial l r) (by simp)

theorem stable_exists (l r : Board n W) : ∃ p, Stable l r p := by
  obtain ⟨p,h,_⟩ := (correct l r).1
  exact ⟨p,h⟩

theorem perfect (l r : Board n W) : Perfect (galeShapley l r).held := by
  obtain ⟨p,h,s⟩ := (correct l r).1
  exact s.symm ▸ diagonal_iff.mpr h.1

end Xu.Assignment.Deferred
