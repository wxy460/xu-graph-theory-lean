import XuGraph.Chapter07.BoxBoundary

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype W]

def sectionAt (A : Finset (V × W)) (x : V) := A.filter fun p => p.1 = x

omit [Fintype W] in
theorem mem_section : (x,u) ∈ sectionAt A y ↔ (x,u) ∈ A ∧ x = y := by
  simp [sectionAt]

def acrossSection [Fintype V] (D : DGraph V E) (J : DGraph W F) (A : Finset (V × W)) (x y : V) :=
  row ((D.cartesian J).fringe (sectionAt A x)) y

theorem across_eq [Fintype V] (h : D.Arc x y) (d : x ≠ y) :
    acrossSection D J A x y = row A x := by
  ext u
  rw [acrossSection,mem_row,DGraph.mem_fringe,mem_row]
  constructor
  · rintro ⟨_,⟨z,v⟩,i,j⟩
    obtain ⟨b,rfl⟩ := mem_section.mp i
    have e := ((D.cartesian_arc J _ _).mp j).resolve_right fun r => d r.1
    exact (show v = u from e.2) ▸ b
  exact fun i => ⟨fun m => d (mem_section.mp m).2.symm,(x,u),mem_section.mpr ⟨i,rfl⟩,
    (D.cartesian_arc J _ _).mpr (.inl ⟨h,rfl⟩)⟩

variable [Fintype V] [Fintype E] [Fintype F]

def acrossEdges (D : DGraph V E) (J : DGraph W F) (A : Finset (V × W)) (x y : V) :=
  univ.filter (fun i => (D.cartesian J).tail i ∈ sectionAt A x ∧
    ((D.cartesian J).head i).1 = y)

theorem across_count (s : D.Simple) (h : D.Arc x y) :
    (row A x).card = (acrossEdges D J A x y).card := by
  have d := D.arc_distinct s h
  obtain ⟨e,r⟩ := h
  apply card_bij (fun u _ => .inl (e,u))
  · intro u i
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (D.tail e,u) ∈ sectionAt A x ∧ D.head e = y
    rw [DGraph.tail,DGraph.head,r]
    exact ⟨mem_section.mpr ⟨mem_row.mp i,rfl⟩,rfl⟩
  · exact fun u _ v _ a => congrArg Prod.snd (Sum.inl.inj a)
  rintro (⟨f,u⟩ | ⟨v,f⟩) j
  · obtain ⟨a,b⟩ := (mem_filter.mp j).2
    obtain ⟨m,l⟩ := mem_section.mp (show (D.tail f,u) ∈ sectionAt A x from a)
    have w := s.2 ((show D.ends f = (x,y) from Prod.ext l b).trans r.symm)
    exact ⟨u,mem_row.mpr (l ▸ m),by rw [w]⟩
  obtain ⟨a,b⟩ := (mem_filter.mp j).2
  exact (d ((mem_section.mp (show (v,J.tail f) ∈ sectionAt A x from a)).2.symm.trans b)).elim

theorem parallel (s : D.Simple) (h : D.Arc x y) (i : x ∈ atFirst A) :
    (acrossSection D J A x y).card = (sectionAt A x).card ∧
    (sectionAt A x).card = (acrossEdges D J A x y).card ∧
    1 ≤ (acrossEdges D J A x y).card := by
  rw [across_eq h (D.arc_distinct s h),← across_count s h]
  exact ⟨row_card _ _,(row_card _ _).symm,card_pos.mpr (first_iff.mp i)⟩

end Boxes

end
end Xu
