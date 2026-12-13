import XuGraph.Chapter05.TourTree

namespace Xu.Salesman

open Finset
variable {V W : Type*} {M N : List (V × V)} {s : Finset V} {l : List V} {x : V}

def endpoints (M : List (V × V)) := M.flatMap fun p => [p.1,p.2]

def Pairs (s : Finset V) (M : List (V × V)) := (endpoints M).Perm s.toList

def group : List V → List (V × V)
  | x :: y :: r => (x,y) :: group r
  | _ => []

theorem grouped {l : List V} (h : Even l.length) : endpoints (group l) = l := by
  match l with
  | [] => rfl
  | [_] => simp at h
  | x :: y :: r =>
    have e : Even r.length := by
      simpa only [List.length_cons,Nat.even_add_one,not_not] using h
    change x :: y :: endpoints (group r) = _
    rw [grouped e]

theorem group_endpoints (M : List (V × V)) : group (endpoints M) = M := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    change p :: group (endpoints M) = _
    rw [ih]

def allPairs (l : List V) := l.permutations'.map group

theorem mem_allPairs (e : Even s.card) (h : l.Perm s.toList) :
    M ∈ allPairs l ↔ Pairs s M := by
  rw [allPairs,List.mem_map]
  constructor
  · rintro ⟨t,a,rfl⟩
    have b := (List.mem_permutations'.mp a).trans h
    rw [Pairs,grouped (by rwa [b.length_eq,length_toList])]
    exact b
  intro u
  exact ⟨_,List.mem_permutations'.mpr (List.Perm.trans u h.symm),group_endpoints _⟩

theorem Pairs.count [DecidableEq V] (h : Pairs s M) (v : V) :
    (endpoints M).count v = if v ∈ s then 1 else 0 := by
  rw [List.Perm.count_eq h,(nodup_toList _).count]
  simp

variable [AddCommMonoid W] {d : V → V → W}

def pairCost (d : V → V → W) (M : List (V × V)) := (M.map fun e => d e.1 e.2).sum

theorem alternating (d : V → V → W) (x y : V) (l : List V) (e : Even (l.length+1)) :
    pairCost d (group (x :: l)) + pairCost d (group (l ++ [y])) = via d x l y := by
  match l with
  | [] => simp at e
  | [a] => simp [pairCost,group,via]
  | a :: b :: r =>
    have t : Even (r.length+1) := by
      simpa only [List.length_cons,Nat.even_add_one,not_not] using e
    have u := alternating d b y r t
    change (d x a + pairCost d (group (b :: r))) +
      (d a b + pairCost d (group (r ++ [y]))) = _
    rw [via,via,← u]
    rw [add_add_add_comm]
    simp only [add_assoc]

variable [LinearOrder W]

def BestPairs (d : V → V → W) (s : Finset V) (M : List (V × V)) :=
  Pairs s M ∧ ∀ N, Pairs s N → pairCost d M ≤ pairCost d N

def choosePairs (d : V → V → W) (l : List V) := (allPairs l).argmin (pairCost d)

theorem choosePairs_correct (d : V → V → W) (e : Even s.card) (h : l.Perm s.toList) :
    ∃ M, choosePairs d l = some M ∧ BestPairs d s M := by
  classical
  cases m : choosePairs d l with
  | none =>
    have a : group l ∈ allPairs l := List.mem_map.mpr
      ⟨_,List.mem_permutations'.mpr (.refl _),rfl⟩
    rw [List.argmin_eq_none.mp m] at a
    exact (List.not_mem_nil a).elim
  | some a =>
    have b := List.argmin_eq_some_iff.mp m
    exact ⟨_,rfl,(mem_allPairs e h).mp b.1,fun N u => b.2.1 N ((mem_allPairs e h).mpr u)⟩

theorem best_pairs_exists (d : V → V → W) (e : Even s.card) : ∃ M, BestPairs d s M := by
  obtain ⟨a,_,t⟩ := choosePairs_correct d e (.refl _)
  exact ⟨a,t⟩

omit [LinearOrder W] in
theorem cyclic_pairs (d : V → V → W) (e : Even s.card) (u : (x :: l).Perm s.toList) :
    ∃ M N, Pairs s M ∧ Pairs s N ∧ pairCost d M + pairCost d N = via d x l x := by
  have even : Even (x :: l).length := by rwa [u.length_eq,length_toList]
  have a : (l ++ [x]).Perm s.toList := List.perm_append_comm.trans u
  have b : Even (l ++ [x]).length := by rwa [a.length_eq,length_toList]
  exact ⟨group (x :: l),group (l ++ [x]),by rwa [Pairs,grouped even],
    by rwa [Pairs,grouped b],alternating _ _ _ _ even⟩

variable [IsOrderedCancelAddMonoid W]

theorem Distances.nonneg_via (m : Distances d) (x y : V) (l : List V) :
    0 ≤ via d x l y := (m.nonneg _ _).trans (m.direct _ _ _)

theorem subset_tour [DecidableEq V] (m : Distances d) (u : Visits x l) (a : s.Nonempty) :
    ∃ y r, (y :: r).Perm s.toList ∧ via d y r y ≤ via d x l x := by
  obtain ⟨y,b⟩ := a
  obtain ⟨q,h,k⟩ := reroot d u y
  let f : V → Bool := fun i => decide (i ∈ s)
  have w : (y :: q.filter f).Nodup := by
    simpa [f,b] using List.Nodup.filter f h.1
  refine ⟨y,q.filter f,(List.perm_ext_iff_of_nodup w (nodup_toList _)).mpr ?_,
    (m.shorten List.filter_sublist y y).trans_eq k⟩
  intro v
  rw [mem_toList,List.mem_cons,List.mem_filter]
  rcases List.mem_cons.mp (h.2 v) with rfl|t
  · simp [b]
  simp only [t,f,decide_eq_true_eq,true_and]
  exact ⟨fun z => z.elim (fun a => a.symm ▸ b) id,Or.inr⟩

theorem half_tour (m : Distances d) (e : Even s.card) (u : Visits x l) (h : BestPairs d s M) :
    pairCost d M + pairCost d M ≤ via d x l x := by
  classical
  rcases s.eq_empty_or_nonempty with a|a
  · subst s
    have p : Pairs ∅ ([] : List (V × V)) := by simp [Pairs,endpoints]
    have z := h.2 _ p
    simp [pairCost] at z
    exact (add_nonpos z z).trans (m.nonneg_via _ _ _)
  obtain ⟨v,r,t,g⟩ := subset_tour m u a
  obtain ⟨A,B,j,k,f⟩ := cyclic_pairs d e t
  exact ((add_le_add (h.2 A j) (h.2 B k)).trans_eq f).trans g

end Xu.Salesman
