import XuGraph.Chapter06.AtlasExtend

namespace Xu.UGraph
open Set
open scoped Classical
namespace Atlas
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {n a b m : ℕ}

def sum (n : ℕ) (f : Fin n → ℕ) := ((List.finRange n).map f).sum

theorem sum_eq (f : Fin n → ℕ) : sum n f = ∑ i, f i := by
  rw [sum,← List.ofFn_eq_map,Fin.sum_ofFn]

def deg (n a i : ℕ) : ℕ := sum n fun j => (link a i j).toNat

def common (n a i j : ℕ) : ℕ :=
  sum n fun k => (link a i k && link a j k).toNat

def score (n a : ℕ) : ℕ :=
  sum n fun i => sum n fun j =>
    if link a i j then (1 + deg n a i + deg n a j + 2*common n a i j)^2 else 0

theorem reindex (p : Equiv.Perm (Fin n)) {f g : Fin n → ℕ}
    (h : ∀ i, f i = g (p i)) : sum n f = sum n g := by
  rw [sum_eq,sum_eq,← Equiv.sum_comp p g]
  exact Finset.sum_congr rfl fun i _ => h i

theorem score_eq (p : Equiv.Perm (Fin n))
    (h : ∀ i j : Fin n, link a i j = link b (p i) (p j)) : score n a = score n b := by
  have d (i : Fin n) : deg n a i = deg n b (p i) :=
    reindex p fun j => congrArg Bool.toNat (h i j)
  have c (i j : Fin n) : common n a i j = common n b (p i) (p j) := by
    apply reindex p
    intro k
    rw [h i k,h j k]
  apply reindex p
  intro i
  apply reindex p
  intro j
  rw [h i j,d i,d j,c i j]

theorem same_score (g : Labels G n a) (h : Labels H n b) (u : G.Isomorphic H) :
    score n a = score n b := by
  obtain ⟨p,hp⟩ := g
  obtain ⟨q,hq⟩ := h
  obtain ⟨u⟩ := u
  refine score_eq ((p.trans u.vertex).trans q.symm) fun i j => Bool.eq_iff_iff.mpr ?_
  simpa only [Equiv.trans_apply,← hq,Equiv.apply_symm_apply,← u.adj] using (hp i j).symm

theorem same_graph (g : Labels G n a) (h : Labels H n a) (s : G.Simple) (t : H.Simple) :
    G.Isomorphic H := by
  obtain ⟨p,hp⟩ := g
  obtain ⟨q,hq⟩ := h
  refine (iso_iff s.2 t.2).mpr ⟨p.symm.trans q,fun i j => ?_⟩
  rw [Equiv.trans_apply,Equiv.trans_apply,hq,← hp,p.apply_symm_apply,p.apply_symm_apply]

def valid (n a : ℕ) := all n fun i => !link a i i &&
  (all n fun j => link a i j == link a j i)

def raw (ok : valid n a) : SimpleGraph (Fin n) where
  Adj i j := link a i j
  symm := by
    simp only [valid,all_iff,Bool.and_eq_true,beq_iff_eq] at ok
    exact fun i j h => ((ok i).2 j).symm.trans h
  loopless := by
    simp only [valid,all_iff,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨fun i h => Bool.false_ne_true (((ok i).1).symm.trans h)⟩

theorem present [NeZero n] (ok : valid n a) : Labels (asGraph (raw ok)) n a :=
  ⟨Equiv.refl _,asGraph_adj (raw ok)⟩

def rooted (n a : ℕ) := all n fun i => i.val == 0 ||
  someAt n fun j => decide (j < i) && link a i j

theorem connects (l : Labels G n a) (r : rooted n a) : G.Connected := by
  obtain ⟨p,t⟩ := l
  simp only [rooted,all_iff,Bool.or_eq_true,beq_iff_eq,some_iff,Bool.and_eq_true,
    decide_eq_true_eq] at r
  obtain ⟨v⟩ := G.vertices
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt (p.symm v).isLt⟩
  have q (i : Fin n) : G.related.r (p i) (p z) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases r i with h|⟨j,b,a⟩
      · have w : i = z := Fin.ext h
        rw [w]
      exact Relation.ReflTransGen.head ((t i j).mpr a) (ih _ b)
  intro x y
  obtain ⟨i,rfl⟩ := p.surjective x
  obtain ⟨j,rfl⟩ := p.surjective y
  exact G.related.trans (q i) (G.related.symm (q j))

end Atlas

end Xu.UGraph
