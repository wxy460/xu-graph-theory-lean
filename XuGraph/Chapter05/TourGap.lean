import XuGraph.Chapter05.TourOrders
import XuGraph.Chapter01.GirthFour
import XuGraph.Chapter02.Complexity

namespace Xu.Salesman
variable {V E : Type*} {G : UGraph V E} {x y : V} {l : List V}
open scoped Classical

noncomputable def penalty (G : UGraph V E) (k : ℕ) (i j : V) :=
  if i = j then 0 else if G.Adj i j then 1 else 1 + k

theorem penalty_metric (G : UGraph V E) : Distances (penalty G 1) := by
  refine ⟨fun i => by simp [penalty],?_,fun _ _ => Nat.zero_le _,?_⟩
  · intro i j
    have b : G.Adj i j ↔ G.Adj j i := ⟨G.adj_symm,G.adj_symm⟩
    simp only [penalty,eq_comm (a := i) (b := j),b]
  intro i j z
  by_cases a : i = j
  · subst j
    simp [penalty]
  by_cases b : j = z
  · subst z
    simp [penalty]
  simp only [penalty,if_neg a,if_neg b]
  split_ifs <;> omega

theorem gap (G : UGraph V E) (k : ℕ) (h : (x :: (l ++ [y])).IsChain (· ≠ ·)) :
    (x :: (l ++ [y])).IsChain G.Adj ∧ via (penalty G k) x l y = l.length + 1 ∨
      l.length + 1 + k ≤ via (penalty G k) x l y := by
  induction l generalizing x with
  | nil =>
    have a := (List.isChain_cons_cons.mp h).1
    by_cases b : G.Adj x y
    · left
      simp [List.isChain_cons_cons,b,via,penalty,a]
    right
    simp [via,penalty,a,b]
  | cons z l ih =>
    obtain ⟨a,t⟩ := List.isChain_cons_cons.mp h
    rw [via,List.length_cons,List.cons_append,List.isChain_cons_cons]
    rcases ih t with ⟨b,e⟩ | e
    · by_cases c : G.Adj x z
      · exact .inl ⟨⟨c,b⟩,by simp only [penalty,if_neg a,if_pos c,e];omega⟩
      right
      simp only [penalty,if_neg a,if_neg c,e]
      omega
    right
    simp only [penalty,if_neg a]
    split <;> omega

theorem unit_cost (G : UGraph V E) (k : ℕ) (h : (x :: (l ++ [y])).IsChain (· ≠ ·))
    (a : (x :: (l ++ [y])).IsChain G.Adj) :
    via (penalty G k) x l y = l.length + 1 := by
  induction l generalizing x with
  | nil =>
    simp [via,penalty,(List.isChain_cons_cons.mp h).1,(List.isChain_cons_cons.mp a).1]
  | cons z l ih =>
    obtain ⟨b,t⟩ := List.isChain_cons_cons.mp h
    obtain ⟨c,u⟩ := List.isChain_cons_cons.mp a
    rw [via,ih t u]
    simp only [penalty,if_neg b,if_pos c,List.length_cons]
    omega

variable [Fintype V]

theorem Visits.steps (n : 2 ≤ Fintype.card V) (u : Visits x l) :
    (x :: (l ++ [x])).IsChain (· ≠ ·) := by
  letI : Nonempty V := ⟨x⟩
  apply (adjacent n (full_complete V) u).imp
  rintro a b ⟨e,s⟩ rfl
  exact (full_complete V).1.1 e (by rw [UGraph.Loop,s];simp)

theorem hamilton_penalty (n : 3 ≤ Fintype.card V) (k : ℕ) (p : 0 < k) :
    G.Hamiltonian ↔ ∃ x l, Visits x l ∧ via (penalty G k) x l x ≤ Fintype.card V := by
  rw [hamilton_orders n]
  constructor
  · rintro ⟨i,t,u,a⟩
    exact ⟨i,t,u,((unit_cost G k (u.steps (by omega)) a).trans u.length).le⟩
  rintro ⟨i,t,u,b⟩
  rcases gap G k (u.steps (by omega)) with ⟨a,_⟩ | v
  · exact ⟨i,t,u,a⟩
  rw [u.length] at v
  omega

theorem distinguish (n : 3 ≤ Fintype.card V) (k : ℕ) (u : Visits x l)
    (h : ∀ i t, Visits i t → via (penalty G (k * Fintype.card V)) x l x ≤
        k * via (penalty G (k * Fintype.card V)) i t i) :
    G.Hamiltonian ↔ via (penalty G (k * Fintype.card V)) x l x ≤ k * Fintype.card V := by
  constructor
  · intro a
    obtain ⟨i,t,v,b⟩ := (hamilton_orders n).mp a
    exact (h i t v).trans_eq (congrArg (k * ·) ((unit_cost G _ (v.steps (by omega)) b).trans v.length))
  intro a
  rcases gap G (k * Fintype.card V) (u.steps (by omega)) with ⟨b,_⟩ | b
  · exact (hamilton_orders n).mpr ⟨x,l,u,b⟩
  rw [u.length] at b
  omega

end Xu.Salesman

namespace Xu.Complexity
open Salesman

def encodeCosts (n : ℕ) (d : Fin n → Fin n → ℕ) (b : ℕ) : Word :=
  List.replicate n true ++ [false] ++ (List.finRange n).flatMap (fun i =>
    (List.finRange n).flatMap fun j => List.replicate (d i j) true ++ [false]) ++ List.replicate b true

def salesmanLanguage : Problem :=
  {a | ∃ (n : ℕ) (d : Fin n → Fin n → ℕ) (b : ℕ), 3 ≤ n ∧ Distances d ∧ encodeCosts n d b = a ∧
    ∃ x l, Visits x l ∧ via d x l x ≤ b}

def SalesmanNPComplete := NPComplete salesmanLanguage

def oneTwoLanguage : Problem :=
  {a | ∃ (n m : ℕ) (G : UGraph (Fin n) (Fin m)), G.Simple ∧ 3 ≤ n ∧ encodeGraph G = a ∧
    ∃ x l, Visits x l ∧ via (penalty G 1) x l x ≤ n}

theorem one_two : oneTwoLanguage = hamiltonLanguage := by
  ext a
  constructor
  · rintro ⟨n,m,G,s,h,t,b⟩
    have u : 3 ≤ Fintype.card (Fin n) := by simpa using h
    exact ⟨n,m,G,s,t,(hamilton_penalty u 1 (by decide)).mpr (by simpa using b)⟩
  rintro ⟨n,m,G,s,t,v⟩
  have h : 3 ≤ Fintype.card (Fin n) := by
    obtain ⟨x,p,b⟩ := v
    exact (G.simple_cycle_lower s p b.1).trans_eq b.length_eq
  exact ⟨n,m,G,s,by simpa using h,t,by simpa using (hamilton_penalty h 1 (by decide)).mp v⟩

theorem restricted_complete (h : HamiltonNPComplete) : NPComplete oneTwoLanguage :=
  one_two.symm ▸ (show NPComplete hamiltonLanguage from h)

abbrev TourAlgorithm := ∀ n m, UGraph (Fin n) (Fin m) → Fin n × List (Fin n)

def WithinFactor (k : ℕ) (A : TourAlgorithm) :=
  ∀ (n m : ℕ) (G : UGraph (Fin n) (Fin m)), G.Simple → 3 ≤ n →
    Visits (A n m G).1 (A n m G).2 ∧
      ∀ y r, Visits y r → via (penalty G (k*n)) (A n m G).1 (A n m G).2 (A n m G).1 ≤
        k * via (penalty G (k*n)) y r y

def testLength (k : ℕ) (A : TourAlgorithm) : Problem :=
  {a | ∃ (n m : ℕ) (G : UGraph (Fin n) (Fin m)), G.Simple ∧ 3 ≤ n ∧ encodeGraph G = a ∧
    via (penalty G (k*n)) (A n m G).1 (A n m G).2 (A n m G).1 ≤ k*n}

theorem factor_implies_p_np {A : TourAlgorithm} {k : ℕ} (hp : HamiltonNPComplete)
    (run : WithinFactor k A) (h : P (testLength k A)) : ∀ B, NP B ↔ P B := by
  apply (np_complete_iff hp).mp
  have e : testLength k A = hamiltonLanguage := by
    ext a
    constructor
    · rintro ⟨n,m,G,s,t,b,z⟩
      obtain ⟨u,v⟩ := run n m G s t
      have r : 3 ≤ Fintype.card (Fin n) := by simpa using t
      exact ⟨n,m,G,s,b,(distinguish (G := G) r k u (by simpa using v)).mpr (by simpa using z)⟩
    rintro ⟨n,m,G,s,b,w⟩
    have r : 3 ≤ Fintype.card (Fin n) := by
      obtain ⟨x,p,c⟩ := w
      exact (G.simple_cycle_lower s p c.1).trans_eq c.length_eq
    obtain ⟨u,v⟩ := run n m G s (by simpa using r)
    exact ⟨n,m,G,s,by simpa using r,b,
      by simpa using (distinguish r k u (by simpa using v)).mp w⟩
  exact e ▸ h

end Xu.Complexity
