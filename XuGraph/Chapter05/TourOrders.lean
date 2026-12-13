import XuGraph.Chapter05.SalesmanCycle

namespace Xu.Salesman
open Finset
variable {V E W : Type*} {G : UGraph V E} {d : V → V → W} {w : E → W}
    {x y : V} {l r : List V} {R : V → V → Prop}

def Admissible (G : UGraph V E) (x : V) (l : List V) :=
  (x :: (l ++ [x])).IsChain G.Adj

theorem chain_split (R : V → V → Prop) (x y z : V) (l r : List V) :
    (x :: ((l ++ y :: r) ++ [z])).IsChain R ↔
      (x :: (l ++ [y])).IsChain R ∧ (y :: (r ++ [z])).IsChain R := by
  induction l generalizing x with
  | nil => simp [List.isChain_cons_cons]
  | cons a l ih => simp only [List.cons_append,List.isChain_cons_cons,ih,and_assoc]

theorem Admissible.rotate (h : Admissible G x (l ++ y :: r)) :
    Admissible G y (r ++ x :: l) := by
  rw [Admissible,chain_split] at h ⊢
  exact h.symm

theorem walk_adj (p : G.Walk x y) : p.vertices.IsChain G.Adj := by
  induction p with
  | nil => simp [Chain.vertices]
  | cons e a q ih =>
    cases q with
    | nil => exact .cons_cons ⟨e,a⟩ (List.IsChain.singleton _)
    | cons f b r => exact .cons_cons ⟨e,a⟩ ih

theorem cycle_adj {p : G.Walk x x} (h : p.HamiltonCycle) :
    Admissible G x p.interior := by
  have a := walk_adj p
  rw [Admissible,← p.last_of_tail h.1.1]
  cases p with
  | nil => exact (Nat.lt_irrefl _ h.1.1).elim
  | cons => exact a

theorem hamilton_orders [Fintype V] (n : 3 ≤ Fintype.card V) :
    G.Hamiltonian ↔ ∃ x l, Visits x l ∧ Admissible G x l := by
  constructor
  · rintro ⟨x,p,h⟩
    exact ⟨_,_,cycle_visits (G := G) h,cycle_adj h⟩
  rintro ⟨x,l,u,b⟩
  obtain ⟨p,h,_⟩ := list_cycle (G := G) n u b
  exact ⟨x,p,h⟩

theorem reroot_admissible [AddCommMonoid W] (d : V → V → W) (u : Visits x l)
    (h : Admissible G x l) (y : V) :
    ∃ r, Visits y r ∧ Admissible G y r ∧ via d y r y = via d x l x := by
  rcases List.mem_cons.mp (u.2 y) with rfl|t
  · exact ⟨l,u,h,rfl⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem t
  exact ⟨_,u.rotate,h.rotate,(rotate d _ _ _ _).symm⟩

theorem best_admissible [Fintype V] [AddCommMonoid W] [LinearOrder W]
    (n : 3 ≤ Fintype.card V) (k : Represents G w d) (u : Visits x l)
    (a : Admissible G x l) (b : ∀ r, Visits x r → Admissible G x r → via d x l x ≤ via d x r x) :
    ∃ p : G.Walk x x, BestCycle w p ∧ p.interior = l ∧ p.pathWeight w = via d x l x := by
  obtain ⟨p,h,rfl⟩ := list_cycle (G := G) n u a
  refine ⟨p,⟨h,fun z q t => ?_⟩,rfl,k.cost p h.1.1⟩
  obtain ⟨r,i,j,e⟩ := reroot_admissible d (cycle_visits (G := G) t) (cycle_adj t) x
  rw [k.cost p h.1.1,k.cost q t.1.1]
  exact (b r i j).trans_eq e

variable [Fintype V]

noncomputable def orders [DecidableEq V] (x : V) := (univ.erase x).toList.permutations'.toFinset

theorem mem_orders [DecidableEq V] : l ∈ orders x ↔ Visits x l := by
  rw [orders,List.mem_toFinset,orders_iff]

theorem count_orders [DecidableEq V] (x : V) :
    (orders x).card = (Fintype.card V - 1).factorial := by
  have p := List.permutations_perm_permutations' (univ.erase x).toList
  rw [orders,List.toFinset_card_of_nodup (p.nodup_iff.mp (List.nodup_permutations _
    (nodup_toList _))),← p.length_eq,List.length_permutations,length_toList,
    card_erase_of_mem (mem_univ x),card_univ]

omit [Fintype V] in
theorem Visits.reverse (h : Visits x l) : Visits x l.reverse := by
  exact ⟨((List.reverse_perm l).cons x).nodup_iff.mpr h.1,
    fun i => ((List.reverse_perm l).cons x).mem_iff.mpr (h.2 i)⟩

theorem Visits.not_reverse (n : 3 ≤ Fintype.card V) (h : Visits x l) : l ≠ l.reverse := by
  have z := h.length
  intro e
  have a := congrArg (fun r : List V => r[0]?) e
  dsimp only at a
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp;omega),
    Option.some.injEq,List.getElem_reverse] at a
  have := (List.nodup_cons.mp h.1).2.getElem_inj_iff.mp a
  omega

variable [LinearOrder V]

noncomputable def representatives (x : V) := (orders x).filter fun l => l < l.reverse

theorem choose_direction (n : 3 ≤ Fintype.card V) (h : Visits x l) :
    (l ∈ representatives x ∨ l.reverse ∈ representatives x) ∧
    ¬(l ∈ representatives x ∧ l.reverse ∈ representatives x) := by
  simp only [representatives,mem_filter,mem_orders,h,h.reverse,List.reverse_reverse,true_and]
  exact ⟨lt_or_gt_of_ne (h.not_reverse n),fun a => a.1.not_ge a.2.le⟩

theorem count_cycles (n : 3 ≤ Fintype.card V) (x : V) :
    (representatives x).card = (Fintype.card V - 1).factorial / 2 := by
  have a : (representatives x).card = ((orders x).filter fun l => ¬ l < l.reverse).card := by
    refine card_bij (fun l _ => l.reverse) ?_ (fun _ _ _ _ h => List.reverse_injective h) ?_
    · intro l q
      obtain ⟨t,b⟩ := mem_filter.mp q
      rw [mem_filter,List.reverse_reverse]
      exact ⟨mem_orders.mpr (mem_orders.mp t).reverse,b.not_ge ∘ le_of_lt⟩
    intro l q
    obtain ⟨t,b⟩ := mem_filter.mp q
    have u := mem_orders.mp t
    refine ⟨l.reverse,?_,List.reverse_reverse _⟩
    rw [representatives,mem_filter,List.reverse_reverse]
    exact ⟨mem_orders.mpr u.reverse,lt_of_le_of_ne (le_of_not_gt b) (u.not_reverse n).symm⟩
  have e := card_filter_add_card_filter_not (s := orders x) fun l => l < l.reverse
  rw [count_orders,← a] at e
  change (representatives x).card + _ = _ at e
  omega

end Xu.Salesman
