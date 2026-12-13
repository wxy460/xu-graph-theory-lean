import XuGraph.Chapter06.ColorTable
import XuGraph.Chapter01.EndVertices

namespace Xu.UGraph
open Set
open scoped Classical
namespace Atlas
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {n a b m : ℕ}

def all (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).all f
def someAt (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).any f

@[simp] theorem all_iff {f : Fin n → Bool} : all n f ↔ ∀ i, f i := by
  simp [all,List.all_eq_true,List.mem_finRange]

@[simp] theorem some_iff {f : Fin n → Bool} : someAt n f ↔ ∃ i, f i := by
  simp [someAt,List.any_eq_true,List.mem_finRange]

def link (a i j : ℕ) := a.testBit (6*i+j)

def Labels (G : UGraph V E) (n a : ℕ) :=
  ∃ p : Fin n ≃ V, ∀ i j, G.Adj (p i) (p j) ↔ link a i j

def Covers (n : ℕ) (L : List ℕ) :=
  ∀ {V E : Type*} [Fintype V] (G : UGraph V E), G.order = n → G.Simple → G.Connected →
    ∃ a ∈ L, Labels G n a

theorem number (l : Labels G n a) [Fintype V] : G.order = n := by
  obtain ⟨p,_⟩ := l
  exact (Fintype.card_congr p).symm.trans (Fintype.card_fin _)

theorem one : Covers 1 [0] := by
  intro V E t G card s _
  let p := (Fintype.equivFinOfCardEq (show Fintype.card V = 1 from card)).symm
  refine ⟨0,by simp,p,fun i j => ?_⟩
  obtain rfl : i = j := Subsingleton.elim _ _
  simp [link,show ¬G.Adj (p i) (p i) from by exact fun h => Loopless.ne (G := G) s.1 h rfl]

theorem bits (f : Fin n → Bool) : ∃ m < 2^n, ∀ i, m.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,t,p⟩ := ih fun i => f i.succ
    refine ⟨Nat.bit (f 0) q,?_,?_⟩
    · rw [Nat.bit_val,pow_succ]
      cases f 0 <;> simp [Bool.toNat] <;> omega
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.testBit_zero,Nat.bit_val]
      cases f 0 <;> simp [Nat.add_mod]
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (p i)

def add (a m i j : ℕ) : Bool :=
  if i = 0 then j != 0 && m.testBit (j-1)
  else if j = 0 then m.testBit (i-1) else link a (i-1) (j-1)

def digit (w i : ℕ) := w / 8^i % 8

def certify (n a m b w : ℕ) : Bool :=
  all (n+1) fun i => decide (digit w i < n+1) &&
    all (n+1) fun j => (digit w i != digit w j || i == j) &&
      (add a m i j == link b (digit w i) (digit w j))

def Extends (n a m b : ℕ) :=
  ∃ p : Equiv.Perm (Fin (n+1)), ∀ i j : Fin (n+1), add a m i j = link b (p i) (p j)

theorem certificate {w : ℕ} (ok : certify n a m b w) : Extends n a m b := by
  simp only [certify,all_iff,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at ok
  let f := fun i : Fin (n+1) => (⟨digit w i,(ok i).1⟩ : Fin (n+1))
  have inj : Function.Injective f := fun i j h =>
    ((ok i).2 j).1.resolve_left (not_not.mpr (congrArg Fin.val h))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i j => ((ok i).2 j).2⟩

def row (n a : ℕ) (L : List ℕ) (r : List (ℕ × ℕ)) : Bool :=
  (List.range (2^n-1)).all fun i =>
    let w := r[i]?.getD (0,0)
    L.contains w.1 && certify n a (i+1) w.1 w.2

def Step (n : ℕ) (A B : List ℕ) := ∀ a ∈ A, ∀ m, 0 < m → m < 2^n →
  ∃ b ∈ B, Extends n a m b

def stage (n : ℕ) (A B : List ℕ) (R : List (List (ℕ × ℕ))) : Bool :=
  (List.range A.length).all fun i => row n (A[i]?.getD 0) B (R[i]?.getD [])

theorem row_ok {L : List ℕ} {r : List (ℕ × ℕ)} (h : row n a L r) :
    ∀ m, 0 < m → m < 2^n → ∃ b ∈ L, Extends n a m b := by
  rintro (_|i) u k
  · omega
  have q := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,List.contains_iff_mem] at q
  exact ⟨_,q.1,certificate q.2⟩

theorem stage_ok {A B : List ℕ} {R : List (List (ℕ × ℕ))}
    (h : stage n A B R) : Step n A B := by
  intro a i
  obtain ⟨j,b,rfl⟩ := List.getElem_of_mem i
  have q := List.all_eq_true.mp h j (List.mem_range.mpr b)
  simp only [List.getElem?_eq_getElem b,Option.getD_some] at q
  exact row_ok q

universe u v

theorem extend {A B : List ℕ} (pos : 0 < n) (ih : Covers.{u,v} n A)
    (hs : Step n A B) : Covers.{u,v} (n+1) B := by
  intro V E v G order s connected
  change Fintype.card V = n+1 at order
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,d,keep,_⟩ := G.two_endpoints connected
  let T := Subgraph.induced G.Inc {z | z ≠ x} ⟨y,d.symm⟩
  have size : (G.restrict T).order = n := by
    rw [UGraph.order,← Nat.card_eq_fintype_card]
    change Nat.card {z : V // z ≠ x} = _
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun z => z = x),Fintype.card_subtype_eq,order]
    omega
  have join : (G.restrict T).Connected := by
    intro i j
    exact Relation.ReflTransGen.mono (fun u v h => G.full_adj T (fun _ hj => hj) u v h) (keep i j)
  obtain ⟨a,ha,p,r⟩ := ih (G.restrict T) size (restrict_simple s T) join
  let f : Fin (n+1) → V := Fin.cons x (fun i => (p i).val)
  have onto : Function.Surjective f := by
    intro z
    by_cases h : z = x
    · exact ⟨0,h.symm⟩
    obtain ⟨j,hj⟩ := p.surjective ⟨z,h⟩
    exact ⟨j.succ,by simp [f,hj]⟩
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simp [order]⟩)
  obtain ⟨m,bound,eq⟩ := bits (n := n) fun i => decide (G.Adj x (p i).val)
  have positive : 0 < m := by
    obtain ⟨z,t,_⟩ := G.neighbor_without connected (x := x) ⟨y,d.symm⟩
    obtain ⟨j,h⟩ := p.surjective z
    by_contra! he
    have t' := eq j
    simp [Nat.eq_zero_of_le_zero he,h,t] at t'
  obtain ⟨b,hb,u,vv⟩ := hs a ha m positive bound
  have edges (i j : Fin (n+1)) : G.Adj (f i) (f j) ↔ add a m i j := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [f,add,show ¬G.Adj x x from fun h => Loopless.ne (G := G) s.1 h rfl]
    · simp [f,add,eq]
    · simp [f,add,eq]
      exact ⟨G.adj_symm,G.adj_symm⟩
    · rename_i i j
      simp only [f,Fin.cons_succ,add,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact Iff.trans ⟨G.full_adj T (fun _ hj => hj) _ _,G.restrict_adj T _ _⟩ (r i j)
  refine ⟨b,hb,u.symm.trans e,fun i j => ?_⟩
  change G.Adj (f (u.symm i)) (f (u.symm j)) ↔ _
  rw [edges,vv,u.apply_symm_apply,u.apply_symm_apply]

end Atlas

end Xu.UGraph
