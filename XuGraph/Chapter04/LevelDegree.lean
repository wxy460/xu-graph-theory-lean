import XuGraph.Chapter04.LevelDivide

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

def edge (x y : ℕ) : Arc := (min x y,max x y)

theorem edge_symm (x y : ℕ) : edge x y = edge y x := by
  simp only [edge,min_comm x y,max_comm x y]

def near (A : Finset Arc) (W : Finset ℕ) (x : ℕ) :=
  W.filter fun y => edge x y ∈ A

def degrees (A : Finset Arc) (W : Finset ℕ) (gs : List Cell) :=
  ∀ g ∈ gs, ∀ x ∈ g.2, #(near A W x) = g.1

theorem degrees_cons :
    degrees A W ((d,s)::gs) ↔ (∀ x ∈ s, #(near A W x) = d) ∧ degrees A W gs := by
  simp [degrees]

theorem degrees_block :
    degrees A W (block d s ++ gs) ↔ (∀ x ∈ s, #(near A W x) = d) ∧ degrees A W gs := by
  unfold block
  split
  · subst s; simp
  · rw [List.cons_append,List.nil_append,degrees_cons]

theorem degrees.step {x : ℕ} (h : degrees A W gs)
    (u : x ∈ W) (s : pool gs ⊆ W.erase x) :
    degrees A (W.erase x) (refineBy (near A (W.erase x) x) gs) := by
  have eq (y) : near A (W.erase x) y = (near A W y).erase x := filter_erase _ _ _
  induction gs with
  | nil => simp [refineBy,degrees]
  | cons g gs ih =>
    obtain ⟨d,b⟩ := g
    rw [pool] at s
    rw [degrees_cons] at h
    rw [refineBy,degrees_block,degrees_block]
    refine ⟨?_,?_,ih h.2 (Subset.trans subset_union_right s)⟩
    · intro y m
      obtain ⟨p,q⟩ := mem_inter.mp m
      have l : x ∈ near A W y := mem_filter.mpr ⟨u,by rw [edge_symm]; exact (mem_filter.mp q).2⟩
      rw [eq,card_erase_of_mem l,h.1 y p]
    intro y m
    obtain ⟨p,q⟩ := mem_sdiff.mp m
    rw [eq]
    by_cases r : x ∈ near A W y
    · have l := (mem_filter.mp r).2
      by_cases a : y = x
      · exact ((mem_erase.mp (s (mem_union_left _ p))).1 a).elim
      exact (q (mem_filter.mpr ⟨mem_erase.mpr ⟨a,(mem_erase.mp (s (mem_union_left _ p))).2⟩,
        (edge_symm y x) ▸ l⟩)).elim
    rw [erase_eq_of_notMem r,h.1 y p]

theorem degrees.feasible (h : degrees A W gs) (u : x ∈ W) (l : #W = n+1)
    (s : pool gs ⊆ W.erase x)
    (sep : separate gs) (simple : ∀ y, edge y y ∉ A) : Feasible n (near A (W.erase x) x) gs := by
  have mem (g) (p : g ∈ gs) : g.2 ⊆ pool gs := by
    clear h s sep
    induction gs with
    | nil => contradiction
    | cons v gs ih =>
      rw [pool]
      rcases List.mem_cons.mp p with rfl|p
      · exact subset_union_left
      exact (ih p).trans subset_union_right
  intro g p
  have hn : g.2.Nonempty := by
    clear h s mem
    induction gs with
    | nil => contradiction
    | cons v gs ih =>
      rw [separate] at sep
      rcases List.mem_cons.mp p with rfl|p
      · exact sep.1
      exact ih sep.2.2 p
  obtain ⟨y,q⟩ := hn
  have ref (y) (q : y ∈ g.2) : y ∈ W.erase x := s (mem g p q)
  have lim (y) : near A W y ⊆ W.erase y := by
    intro t a
    obtain ⟨m,e⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨fun eq => simple y (eq ▸ e),m⟩
  have sz (y) (q : y ∈ g.2) : #(W.erase y) = n := by
    rw [card_erase_of_mem (mem_erase.mp (ref y q)).2,l,Nat.add_sub_cancel]
  constructor
  · rw [← h g p y q,← sz y q]
    exact card_le_card (lim y)
  constructor
  · intro zero
    apply disjoint_left.mpr
    intro z a b
    have r : x ∈ near A W z := mem_filter.mpr ⟨u,by rw [edge_symm];exact (mem_filter.mp b).2⟩
    exact (card_pos.mpr ⟨x,r⟩).ne' ((h g p z a).trans zero)
  intro full z a
  have eq := eq_of_subset_of_card_le (lim z) (by rw [sz z a,h g p z a,full])
  have v := ref z a
  have r : x ∈ near A W z := eq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp v).1.symm,u⟩
  exact mem_filter.mpr ⟨v,by rw [edge_symm];exact (mem_filter.mp r).2⟩

end Xu.Tiling.LevelSearch.Reduced
