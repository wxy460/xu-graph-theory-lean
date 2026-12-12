import XuGraph.Chapter01.BondyChvatal

namespace Xu.Hamilton
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y : V}

noncomputable def low (G : SimpleGraph V) (i : ℕ) := univ.filter (fun x => G.degree x ≤ i)

def PosaCondition (G : SimpleGraph V) :=
  ∀ i : ℕ, 1 ≤ i → 2*i ≤ Fintype.card V → #(low G i) < i

def StrictRange (G : SimpleGraph V) :=
  ∀ i : ℕ, 1 ≤ i → 2*i < Fintype.card V → #(low G i) < i

theorem pos_strict (p : PosaCondition G) : StrictRange G :=
  fun i a b => p i a b.le

theorem strict_mono (p : StrictRange G) (h : G ≤ H) : StrictRange H := by
  intro i a b
  have sub : low H i ⊆ low G i := by
    intro x m
    exact mem_filter.mpr ⟨mem_univ _,(degree_le_of_le h).trans (mem_filter.mp m).2⟩
  exact (card_le_card sub).trans_lt (p i a b)

theorem max_pair (missing : ∃ x y, x ≠ y ∧ ¬G.Adj x y) :
    ∃ x y, x ≠ y ∧ ¬G.Adj x y ∧ G.degree x ≤ G.degree y ∧
      ∀ a b, a ≠ b → ¬G.Adj a b → G.degree a + G.degree b ≤ G.degree x + G.degree y := by
  let S := univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2)
  have m : S.Nonempty := by
    obtain ⟨x,y,h⟩ := missing
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨⟨x,y⟩,mx,top⟩ := S.exists_max_image (fun p => G.degree p.1 + G.degree p.2) m
  have ne : x ≠ y ∧ ¬G.Adj x y := (mem_filter.mp mx).2
  have le (a b : V) (d : a ≠ b) (no : ¬G.Adj a b) :
      G.degree a + G.degree b ≤ G.degree x + G.degree y :=
    top (a,b) (mem_filter.mpr ⟨mem_univ _,d,no⟩)
  rcases le_total (G.degree x) (G.degree y) with l|l
  · exact ⟨x,y,ne.1,ne.2,l,le⟩
  exact ⟨y,x,ne.1.symm,fun m => ne.2 m.symm,l,by rw [add_comm (G.degree y)];exact le⟩

theorem half_bound (closed : Closed G) (ne : x ≠ y) (no : ¬G.Adj x y)
    (le : G.degree x ≤ G.degree y) :
    2*G.degree x ≤ G.degree x + G.degree y ∧ G.degree x + G.degree y ≤ Fintype.card V-1 := by
  have lt := lt_of_not_ge (fun h => no (closed x y ne h))
  omega

theorem low_bound (closed : Closed G) (ne : x ≠ y) (no : ¬G.Adj x y)
    (best : ∀ a b, a ≠ b → ¬G.Adj a b → G.degree a + G.degree b ≤ G.degree x + G.degree y) :
    G.degree x ≤ #(low G (G.degree x)) := by
  have sub : Gᶜ.neighborFinset y ⊆ low G (G.degree x) := by
    intro v m
    obtain ⟨d,n⟩ := (compl_adj ..).mp ((mem_neighborFinset ..).mp m)
    have le := best v y d.symm (fun a => n a.symm)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have card := card_le_card sub
  rw [card_neighborFinset_eq_degree,degree_compl] at card
  have lt := lt_of_not_ge (fun h => no (closed x y ne h))
  omega

theorem closed_complete (n : 3 ≤ Fintype.card V) (closed : Closed G) (p : StrictRange G) :
    ∀ x y, x ≠ y → G.Adj x y := by
  by_contra! missing
  obtain ⟨x,y,ne,no,le,best⟩ := max_pair missing
  have half := half_bound closed ne no le
  have pos : 1 ≤ G.degree x := by
    by_contra l
    have m : x ∈ low G 1 := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact Nat.not_lt_of_le (card_pos.mpr ⟨x,m⟩) (p 1 le_rfl (by omega))
  exact Nat.not_lt_of_ge (low_bound closed ne no best) (p (G.degree x) pos (by omega))

theorem posa_strict [Nonempty V] (n : 3 ≤ Fintype.card V) (p : StrictRange G) : HasCycle G := by
  obtain ⟨a,c⟩ := closure_spec G
  exact (closure_iff G).mpr (complete n (closed_complete n c (strict_mono p a.le)))

theorem posa [Nonempty V] (n : 3 ≤ Fintype.card V) (h : PosaCondition G) : HasCycle G :=
  posa_strict n (pos_strict h)

end Xu.Hamilton
