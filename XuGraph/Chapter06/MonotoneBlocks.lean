import XuGraph.Chapter06.MonotonePaths

namespace Xu.Erdos
variable {m n N : ℕ}

def descendingBlocks (i : Fin (m*n)) : Fin (m*n) :=
  let a := finProdFinEquiv.symm i
  finProdFinEquiv (a.1,a.2.rev)

theorem twice (i : Fin (m*n)) : descendingBlocks (descendingBlocks i) = i := by
  simp only [descendingBlocks,Equiv.symm_apply_apply,Fin.rev_rev,Prod.mk.eta,Equiv.apply_symm_apply]

theorem injective : Function.Injective (@descendingBlocks m n) :=
  Function.LeftInverse.injective twice

theorem compare (a b : Fin m × Fin n) :
    finProdFinEquiv a < finProdFinEquiv b ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := by
  rw [Fin.lt_def,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  have ord (x y : Fin m × Fin n) (d : x.1 < y.1) :
      x.2.val + n * x.1.val < y.2.val + n * y.1.val := by
    have r := Nat.mul_le_mul_left n (show x.1.val + 1 ≤ y.1.val from d)
    rw [Nat.mul_add,Nat.mul_one] at r
    omega
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · exact iff_of_true (ord a b h) (.inl h)
  · simp [h]
  exact iff_of_false (ord b a h).not_gt (fun e => e.elim h.not_gt (fun p => h.ne p.1.symm))

theorem positions (i j : Fin (m*n)) (h : i < j) :
    let a := finProdFinEquiv.symm i
    let b := finProdFinEquiv.symm j
    (descendingBlocks i < descendingBlocks j → a.1 < b.1) ∧
    (descendingBlocks j < descendingBlocks i → a.2 < b.2) := by
  let a := finProdFinEquiv.symm i
  let b := finProdFinEquiv.symm j
  have l := (compare a b).mp (by simpa only [a,b,Equiv.apply_symm_apply])
  change (finProdFinEquiv (a.1,a.2.rev) < finProdFinEquiv (b.1,b.2.rev) → a.1 < b.1) ∧
    (finProdFinEquiv (b.1,b.2.rev) < finProdFinEquiv (a.1,a.2.rev) → a.2 < b.2)
  simp only [compare, Fin.rev_lt_rev]
  rcases l with lt|⟨e,lt⟩
  · exact ⟨fun _ => lt,fun d => (d.elim lt.not_gt (fun k => lt.ne k.1.symm)).elim⟩
  exact ⟨fun d => d.elim id (fun k => (lt.not_gt k.2).elim),fun _ => lt⟩

theorem sharp (g : Fin N → Fin (m*n)) (s : StrictMono g) :
    (StrictMono (descendingBlocks ∘ g) → N ≤ m) ∧
    (StrictAnti (descendingBlocks ∘ g) → N ≤ n) := by
  constructor
  · intro h
    have a : StrictMono (fun i => (finProdFinEquiv.symm (g i)).1) :=
      fun _ _ l => (positions _ _ (s l)).1 (h l)
    simpa using Fintype.card_le_of_injective _ a.injective
  intro h
  have a : StrictMono (fun i => (finProdFinEquiv.symm (g i)).2) :=
    fun _ _ l => (positions _ _ (s l)).2 (h l)
  simpa using Fintype.card_le_of_injective _ a.injective

def reversed (i : Fin 3) : ℤ := 3 - (i.val : ℤ)

theorem value_order :
    Function.Injective reversed ∧
    ([2,1,0] : List (Fin 3)).Pairwise (fun i j => reversed i < reversed j) ∧
    ¬ ([2,1,0] : List (Fin 3)).Pairwise (· < ·) ∧
    ¬ ∃ g : Fin 2 → Fin 3, StrictMono g ∧ StrictMono (reversed ∘ g) := by
  refine ⟨?_,by decide,by decide,?_⟩
  · intro i j h
    unfold reversed at h
    omega
  rintro ⟨g,s,t⟩
  have a := s (show (0 : Fin 2) < 1 by decide)
  have b := t (show (0 : Fin 2) < 1 by decide)
  simp only [Function.comp_apply,reversed] at b
  omega

end Xu.Erdos
