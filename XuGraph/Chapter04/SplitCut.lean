import XuGraph.Chapter04.VertexSplit

namespace Xu.DGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (D : DGraph V E) {x y : V}

def selectEnd (x y : V) : (internalSet x y ⊕ E) → V :=
  Sum.elim Subtype.val (fun e => if D.tail e = x then D.head e else D.tail e)

variable [Fintype V] [Fintype E]

def splitSeparator (x y : V) (C : Set (V ⊕ internalSet x y)) :=
  ((univ.filter ((D.splitBetween x y).Leaves C)).image (D.selectEnd x y)).filter
    (· ∈ internalSet x y)

theorem split_size (C : Set (V ⊕ internalSet x y)) :
    (D.splitSeparator x y C).card ≤ (D.splitBetween x y).outSize C := by
  rw [outSize,← card_filter]
  exact (card_filter_le _ _).trans card_image_le

theorem split_hit (n : ¬D.Arc x y) {C : Set (V ⊕ internalSet x y)}
    (i : Sum.inl x ∈ C) (j : Sum.inl y ∉ C) : Chain.Separator D.step x y (D.splitSeparator x y C) := by
  have pick (e : internalSet x y ⊕ E) (t : (D.splitBetween x y).Leaves C e)
      (m : D.selectEnd x y e ∈ internalSet x y) : D.selectEnd x y e ∈ D.splitSeparator x y C :=
    mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩,m⟩
  refine ⟨fun g => (mem_filter.mp g).2.1 rfl,fun g => (mem_filter.mp g).2.2 rfl,fun p => ?_⟩
  obtain ⟨e,t,a,u,b,w,r⟩ := p.leave (S := {v | Sum.inl v ∈ C}) i j
  have l : a ∈ p.vertices := p.vertex_of_edge D.compatible t
    (by rw [D.compatible r,Sym2.mem_iff]; exact .inl rfl)
  have q : b ∈ p.vertices := p.vertex_of_edge D.compatible t
    (by rw [D.compatible r,Sym2.mem_iff]; exact .inr rfl)
  change Sum.inl a ∈ C at u
  change Sum.inl b ∉ C at w
  have ay : a ≠ y := fun h => j (h ▸ u)
  have bx : b ≠ x := fun h => w (h.symm ▸ i)
  by_cases v : outlet (internalSet x y) a ∈ C
  · have out : (D.splitBetween x y).Leaves C (.inr e) := by
      change outlet _ (D.tail e) ∈ C ∧ Sum.inl (D.head e) ∉ C
      rw [tail,head,r]
      exact ⟨v,w⟩
    have eq : D.selectEnd x y (.inr e) = if a = x then b else a := by
      simp [selectEnd,tail,head,r]
    by_cases k : a = x
    · have by' : b ≠ y := fun h => n ⟨e,by rw [r,k,h]⟩
      rw [if_pos k] at eq
      exact ⟨_,eq.symm ▸ q,pick _ out (by rw [eq];exact ⟨bx,by'⟩)⟩
    rw [if_neg k] at eq
    exact ⟨_,eq.symm ▸ l,pick _ out (by rw [eq];exact ⟨k,ay⟩)⟩
  have m : a ∈ internalSet x y := by
    by_contra h
    rw [outlet,dif_neg h] at v
    contradiction
  rw [outlet,dif_pos m] at v
  exact ⟨a,l,pick (.inl ⟨a,m⟩) ⟨u,v⟩ m⟩

theorem split_lower (d : x ≠ y) (n : ¬ D.Arc x y) :
    Chain.kappa D.step x y ≤ (D.splitBetween x y).localEdge (.inl x) (.inl y) := by
  obtain ⟨C,m⟩ := (D.splitBetween x y).min_out_exists
    (x := Sum.inl x) (y := Sum.inl y) (by simpa using d)
  rw [(D.splitBetween x y).min_out_eq m]
  exact (D.split_hit n m.1 m.2.1).lower.trans (D.split_size C)

end
end Xu.DGraph
