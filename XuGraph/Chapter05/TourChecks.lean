import XuGraph.Chapter05.Christofides
import XuGraph.Chapter05.TourComparison
import XuGraph.Chapter02.TreeRuns

namespace Xu.Salesman

open Finset
variable {V E : Type*} {G : UGraph V E} {w : E → ℕ} {d : V → V → ℕ}

theorem descend (a : Distances d)
    (lo : ∀ e i j, G.ends e = s(i,j) → d i j ≤ w e)
    (step : ∀ i j, i ≠ j → ∃ e k, G.ends e = s(i,k) ∧
      d i j = w e + d k j ∧ d k j < d i j) : Closure G w d := by
  refine ⟨fun i j => ?_,fun p => a.walk_bound lo p⟩
  generalize t : d i j = b
  induction b using Nat.strong_induction_on generalizing i with
  | h b ih =>
    by_cases q : i = j
    · subst i
      exact ⟨.nil j,((a.self j).symm.trans t)⟩
    obtain ⟨e,k,u,r,s⟩ := step i j q
    obtain ⟨p,h⟩ := ih (d k j) (s.trans_eq t) k rfl
    exact ⟨.cons e u p,by rw [Chain.weight_cons,h,← r,t]⟩

def prices (D : DGraph V E) (d : V → V → ℕ) (e : E) := d (D.tail e) (D.head e)

theorem price_edges (D : DGraph V E) (symm : ∀ a b, d a b = d b a) :
    Represents D.underlying (prices D d) d := by
  intro e a b h
  change s(D.tail e,D.head e) = s(a,b) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact symm _ _

theorem check_closure (D : DGraph V E) (a : Distances d)
    (lo : ∀ e, d (D.tail e) (D.head e) ≤ w e)
    (step : ∀ i j, i ≠ j → ∃ e k, D.underlying.ends e = s(i,k) ∧
      d i j = w e + d k j ∧ d k j < d i j) : Closure D.underlying w d :=
  descend a (fun e i j h => (price_edges D a.symm e i j h).symm.trans_le (lo e)) step

variable {n : ℕ} {i : Fin n} {l r : List (Fin n)} {a : Fin n → Fin n → ℕ} {b : ℕ}

def itineraries (i : Fin n) := ((List.finRange n).erase i).permutations'

theorem itinerary_iff : l ∈ itineraries i ↔ Visits i l := by
  have p : ((List.finRange n).erase i).Perm (univ.erase i).toList := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).erase _) (nodup_toList _)]
    intro j
    simp [List.Nodup.mem_erase_iff (List.nodup_finRange _)]
  rw [itineraries,← orders_iff,List.mem_permutations',List.mem_permutations']
  exact ⟨fun t => t.trans p,fun t => t.trans p.symm⟩

theorem solved (h : solve a i (List.finRange n) = some l) : BestTour a i l := by
  obtain ⟨q,k,t⟩ := solve_best a i (List.finRange n) ⟨List.nodup_finRange _,List.mem_finRange⟩
  exact Option.some.inj (k.symm.trans h) ▸ t

theorem optimal_value (h : solve a i (List.finRange n) = some r)
    (u : Visits i l) (v : via a i l i = via a i r i) : BestTour a i l :=
  ⟨u,fun j t s => v.trans_le ((solved h).2 j t s)⟩

theorem optimal_route {F : UGraph (Fin n) E} (m : Closure F w a)
    (u : BestTour a i l) (v : via a i l i = b) : Problem F w b :=
  (m.optimum_iff (fun _ => Nat.zero_le _) _).mpr ⟨i,l,u,v⟩

def feasible (A : V → V → Bool) (x : V) (l : List V) : Bool :=
  (x :: l).zip (l ++ [x]) |>.all (fun t => A t.1 t.2)

theorem feasible_iff {A : V → V → Bool} (g : ∀ i j, A i j ↔ G.Adj i j)
    (x : V) (l : List V) : feasible A x l ↔ Admissible G x l := by
  have f (p : V) (s : List V) :
      ((p :: s).zip (s ++ [x])).all (fun t => A t.1 t.2) ↔
      (p :: (s ++ [x])).IsChain G.Adj := by
    induction s generalizing p with
    | nil => simp [g,List.isChain_cons_cons]
    | cons y r ih =>
      rw [List.cons_append,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,
        List.isChain_cons_cons]
      exact and_congr (g _ _) (ih y)
  exact f x l

def feasibleOrders (A : Fin n → Fin n → Bool) (i : Fin n) :=
  (itineraries i).filter (feasible A i)

theorem original_iff {A : Fin n → Fin n → Bool} {F : UGraph (Fin n) E}
    (g : ∀ i j, A i j ↔ F.Adj i j) :
    l ∈ feasibleOrders A i ↔ Visits i l ∧ Admissible F i l := by
  rw [feasibleOrders,List.mem_filter,itinerary_iff,feasible_iff g]

theorem best_original {A : Fin n → Fin n → Bool} {F : UGraph (Fin n) E}
    (card : 3 ≤ n) (g : ∀ i j, A i j ↔ F.Adj i j) (k : Represents F w a)
    (u : l ∈ feasibleOrders A i)
    (t : (feasibleOrders A i).all fun r => decide (via a i l i ≤ via a i r i)) :
    ∃ p : F.Walk i i, BestCycle w p ∧ p.interior = l ∧ p.pathWeight w = via a i l i := by
  obtain ⟨j,h⟩ := (original_iff g).mp u
  apply best_admissible (by simpa using card) k j h
  exact fun r v s => of_decide_eq_true (List.all_eq_true.mp t r ((original_iff g).mpr ⟨v,s⟩))

theorem check_pairs [DecidableEq V] {s : Finset V} {l : List V} {M : List (V × V)}
    (e : Even s.card) (p : l.Nodup) (h : l.toFinset = s)
    (k : choosePairs d l = some M) : BestPairs d s M := by
  have a : l.Perm s.toList := by
    rw [List.perm_ext_iff_of_nodup p (nodup_toList _)]
    intro i
    rw [mem_toList,← h,List.mem_toFinset]
  obtain ⟨t,b,u⟩ := choosePairs_correct d e a
  exact Option.some.inj (b.symm.trans k) ▸ u

end Xu.Salesman
