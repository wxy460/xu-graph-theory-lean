import XuGraph.Chapter06.SequentialColor
import XuGraph.Chapter06.Brooks
import Mathlib.Data.Finset.Sort

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E} {k : ℕ}

theorem lastSet_mem [Fintype V] (G : UGraph V E) (x y : V) : y ∈ G.lastSet x ↔ G.Adj x y := by
  simp [lastSet]

section
variable [LinearOrder V] (G : UGraph V E) [DecidableRel G.Adj]

def available (x : V) (L : List V) (c : V → Fin k) :=
  univ \ ((L.filter fun y => decide (G.Adj x y)).toFinset.image c)

def chooseColor (x : V) (L : List V) (c : V → Fin (k+1)) : Fin (k+1) :=
  if h : (G.available x L c).Nonempty then (G.available x L c).min' h else 0

def byOrder (k : ℕ) : List V → V → Fin (k+1)
  | [] => fun _ => 0
  | x::xs => let c := byOrder k xs
             Function.update c x (G.chooseColor x xs c)

theorem available_iff {x : V} {L : List V} {c : V → Fin k} {i : Fin k} :
    i ∈ G.available x L c ↔ ∀ y ∈ L, G.Adj x y → c y ≠ i := by
  simp [available]

theorem order_correct [Fintype V] (l : G.Loopless)
    (d : ∀ x, #(G.lastSet x) ≤ k) {L : List V} (o : L.Pairwise (· > ·)) :
    G.ProperOn {x | x ∈ L} (G.byOrder k L) ∧
    ∀ x ∈ L, ∀ i, i < G.byOrder k L x → ∃ y ∈ L, y < x ∧ G.Adj x y ∧ G.byOrder k L y = i := by
  induction L with
  | nil => simp [ProperOn]
  | cons x L ih =>
    obtain ⟨a,t⟩ := List.pairwise_cons.mp o
    obtain ⟨p,u⟩ := ih t
    let c := G.byOrder k L
    let b := G.chooseColor x L c
    have r : (G.available x L c).Nonempty := by
      apply sdiff_nonempty.mpr
      intro s
      have h : #((L.filter fun y => decide (G.Adj x y)).toFinset) ≤ #(G.lastSet x) :=
        card_le_card fun y j => (G.lastSet_mem _ _).mpr (of_decide_eq_true
          (List.mem_filter.mp (List.mem_toFinset.mp j)).2)
      have q := (card_le_card s).trans (card_image_le.trans (h.trans (d x)))
      rw [card_univ,Fintype.card_fin] at q
      omega
    have w : b = (G.available x L c).min' r := dif_pos r
    have m := (G.available_iff).mp (w.symm ▸ min'_mem _ r : b ∈ G.available x L c)
    have f : G.byOrder k (x::L) x = b := Function.update_self ..
    have q (y) (i : y ∈ L) : G.byOrder k (x::L) y = G.byOrder k L y :=
      Function.update_of_ne (a y i).ne _ _
    constructor
    · intro v iv y jy e
      rcases List.mem_cons.mp iv with rfl|i <;> rcases List.mem_cons.mp jy with rfl|j
      · exact (l.ne e rfl).elim
      · rw [f,q _ j]
        exact (m _ j e).symm
      · rw [q _ i,f]
        exact m _ i (G.adj_symm e)
      rw [q _ i,q _ j]
      exact p _ i _ j e
    intro v iv j h
    rcases List.mem_cons.mp iv with u'|i
    · subst v
      rw [f,w] at h
      have na : j ∉ G.available x L c := fun hj => h.not_ge (min'_le _ _ hj)
      rw [G.available_iff] at na
      push Not at na
      obtain ⟨y,t,e,g⟩ := na
      exact ⟨y,List.mem_cons_of_mem _ t,a _ t,e,(q _ t).trans g⟩
    rw [q _ i] at h
    obtain ⟨y,t,g,e,s⟩ := u _ i _ h
    exact ⟨y,List.mem_cons_of_mem _ t,g,e,(q _ t).trans s⟩

def greedyOrder [Fintype V] (k : ℕ) : V → Fin (k+1) := G.byOrder k (univ.sort (· ≥ ·))

theorem greedyOrder_correct [Fintype V] [Fintype E] (s : G.Simple) :
    G.FirstFit (G.greedyOrder G.maxDegree) := by
  have o : (univ.sort (· ≥ ·) : List V).Pairwise (· > ·) :=
    (sortedGT_sort _).pairwise
  have q := G.order_correct (k := G.maxDegree) s.1
    (fun v => (G.lastSet_card s v).trans_le (le_sup' G.degree (mem_univ v))) o
  simpa only [greedyOrder,FirstFit,Proper,ProperOn,Set.mem_setOf_eq,mem_sort,mem_univ,
    forall_true_left,true_and] using q

end

theorem Critical.pair_iff [Fintype V] [Fintype E] [DecidableEq V]
    (h : G.Critical k) (a : 3 ≤ k) :
    (∃ z x y, G.BrooksPair z x y) ↔ 4 ≤ k ∧ ¬ G.Complete := by
  refine ⟨?_,fun ⟨u,n⟩ => h.pair u n⟩
  classical
  rintro ⟨z,x,y,d,i,j,n,c⟩
  refine ⟨?_,fun q => n (q.2 x y d)⟩
  by_contra! b
  have t : k = 3 := by omega
  subst k
  have r := ((critical_three h.simple).mp h).1.2
  have l : G.Loopless := h.simple.1
  have p : G.lastSet z = {x,y} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨mem_univ _,i⟩,mem_filter.mpr ⟨mem_univ _,j⟩⟩
    rw [G.lastSet_card h.simple,r,card_pair d]
  obtain ⟨v,w,u⟩ := exists_mem_notMem_of_card_lt_card
    (show #({z} : Finset V) < #(G.lastSet x) by rw [G.lastSet_card h.simple,r,card_singleton];decide)
  have e := (mem_filter.mp w).2
  have q : v ≠ y := fun m => n (m ▸ e)
  have m : z ∈ ({x,y} : Set V)ᶜ := by simp [l.ne i,l.ne j]
  have f : v ∈ ({x,y} : Set V)ᶜ := by simp [(l.ne e).symm,q]
  obtain ⟨w,hz,_,v',o,_,g⟩ := c.exit m f (Set.mem_singleton z) (show v ∉ ({z} : Set V) by simpa using u)
  change w = z at hz
  subst w
  have b : v' ∈ G.lastSet z := mem_filter.mpr ⟨mem_univ _,g⟩
  rw [p] at b
  exact o (by simpa using b)

end Xu.UGraph
