import XuGraph.Chapter04.ForestPacks

namespace Xu.UGraph.ForestPack
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {A B : Fin k → Finset E}
  {i : Fin k} {e : E} {S : Set V}

theorem Best.reachable (h : Best G A) (r : Reach G A B) : Best G B := by
  cases r with
  | refl => exact h
  | tail _ m => exact m.1

variable [Fintype E]

noncomputable def released (G : UGraph V E) (A : Fin k → Finset E) :=
  univ.filter (fun e => ∃ B, Reach G A B ∧ Free B e)

theorem available (r : Reach G A B) (m : Free B e) : e ∈ released G A :=
  mem_filter.mpr ⟨mem_univ _,B,r,m⟩

theorem Best.free_hit (h : Best G A) (r : Reach G A B) (m : Free B e)
    (a : e ∈ G.cut S) (i : Fin k) :
    ∃ f ∈ B i ∩ released G A, f ∈ G.cut S := by
  have b := h.reachable r
  obtain ⟨C,s,p⟩ := b.dependent m i
  have u : C ⊆ insert e (B i ∩ released G A) := by
    intro f v
    by_cases n : f = e
    · exact mem_insert.mpr (.inl n)
    have j := (mem_insert.mp (s v)).resolve_left n
    obtain ⟨D,w,q⟩ := b.swap m j (forest_swap (b.1.1 i) p s v n)
    exact mem_insert_of_mem (mem_inter.mpr ⟨j,available (r.tail w) q⟩)
  by_contra! no
  have t := G.forest_insert (G.forest_mono (b.1.1 i) inter_subset_left) no a
  exact G.forest_no_cycle.mp t C u p

theorem Best.hit_back (h : Best G A) (r : Reach G A B)
    (a : ∃ f ∈ B i ∩ released G A, f ∈ G.cut S) :
    ∃ f ∈ A i ∩ released G A, f ∈ G.cut S := by
  induction r with
  | refl => exact a
  | @tail B D r m ih =>
    obtain ⟨e,t,l⟩ := m.2
    obtain ⟨f,v,c⟩ := a
    obtain ⟨j,u⟩ := mem_inter.mp v
    apply ih
    rcases mem_insert.mp (l i j) with rfl|j
    · exact h.free_hit r t c i
    exact ⟨_,mem_inter.mpr ⟨j,u⟩,c⟩

theorem Best.cover_cut (h : Best G A) (a : e ∈ released G A) (c : e ∈ G.cut S)
    (i : Fin k) : ∃ f ∈ A i ∩ released G A, f ∈ G.cut S := by
  obtain ⟨B,r,t⟩ := (mem_filter.mp a).2
  exact h.hit_back r (h.free_hit r t c i)

theorem Best.relations (h : Best G A) (i : Fin k) :
    (G.onEdges (A i ∩ released G A)).related = (G.onEdges (released G A)).related := by
  apply Setoid.ext
  intro x y
  constructor
  · apply Relation.ReflTransGen.mono (r := (G.onEdges (A i ∩ released G A)).Adj)
      (p := (G.onEdges (released G A)).Adj)
    rintro _ _ ⟨e,t⟩
    exact ⟨⟨e.val,(mem_inter.mp e.property).2⟩,t⟩
  intro r
  apply ((G.onEdges _).reach_iff_cut x y).mpr
  intro S m n
  obtain ⟨e,t⟩ := ((G.onEdges (released G A)).reach_iff_cut x y).mp r S m n
  obtain ⟨f,u,v⟩ := h.cover_cut e.property (S := S) t i
  exact ⟨⟨f,u⟩,v⟩

theorem Best.rank [Fintype V] (h : Best G A) (i : Fin k) :
    (A i ∩ released G A).card + (G.onEdges (released G A)).components = G.order := by
  have d := G.forest_mono (h.1.1 i) (inter_subset_left (s₂ := released G A))
  have l := (G.onEdges _).forest_size.mp d
  rw [size,Fintype.card_coe,components,h.relations] at l
  exact l

theorem Best.frozen (h : Best G A) :
    ∑ i, (A i \ released G A).card = (released G A)ᶜ.card := by
  have pair : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => A i \ released G A) := by
    intro i _ j _ n
    exact (h.1.2 i j n).mono sdiff_subset sdiff_subset
  have eq : univ.biUnion (fun i => A i \ released G A) = (released G A)ᶜ := by
    ext e
    constructor
    · intro m
      obtain ⟨i,_,l⟩ := mem_biUnion.mp m
      exact mem_compl.mpr (mem_sdiff.mp l).2
    intro m
    have w : ¬Free A e := fun f => mem_compl.mp m (available .refl f)
    unfold Free at w
    push Not at w
    obtain ⟨i,l⟩ := w
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨l,mem_compl.mp m⟩⟩
  exact (card_biUnion pair).symm.trans (congrArg card eq)

theorem Best.identity [Fintype V] (h : Best G A) :
    weight A + k * (G.onEdges (released G A)).components =
      k * G.order + (released G A)ᶜ.card := by
  let r := (G.onEdges (released G A)).components
  have d : ∑ i, ((A i).card + r) = ∑ i, (G.order + (A i \ released G A).card) := by
    apply sum_congr rfl
    intro i _
    have u := h.rank i
    have l := card_sdiff_add_card_inter (A i) (released G A)
    unfold r
    omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,h.frozen] at d
  exact d

end Xu.UGraph.ForestPack
