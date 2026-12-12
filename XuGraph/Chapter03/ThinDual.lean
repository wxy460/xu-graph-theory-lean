import XuGraph.Chapter03.CombinatorialDual

namespace Xu.UGraph
open Finset
variable {V W E ι : Type*} {G : UGraph V E} {H : UGraph W E}

theorem dual_of_even [DecidableEq V] (h : ∀ C, G.EvenOn C ↔ H.CutEdges C) : G.DualOn H := by
  classical
  intro B
  constructor
  · intro c
    refine ⟨⟨(h B).mp (G.cycle_degree c).1,c.nonempty⟩,?_⟩
    rintro A i ⟨k,e,m⟩
    exact (G.cycle_minimal c (i m)).2.2 A i ((h A).mpr k) m
  intro b
  obtain ⟨e,m⟩ := b.1.2
  obtain ⟨C,l,u,c⟩ := G.cycle_in_even ((h B).mpr b.1.1) m
  exact b.2 C l ⟨(h C).mp (G.cycle_degree c).1,e,u⟩ ▸ c

theorem thin_pair (S : Finset ι) (k : S.card ≤ 2) :
    ∃ x y : Option ι, ∀ i, i ∈ S ↔ ¬(x = some i ↔ y = some i) := by
  classical
  by_cases n : S.card = 2
  · obtain ⟨a,b,g,rfl⟩ := card_eq_two.mp n
    exact ⟨some a,some b,fun i => by simp only [Option.some.injEq,mem_insert,mem_singleton];grind⟩
  by_cases p : S.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp p
    exact ⟨some a,none,fun i => by simp [eq_comm]⟩
  obtain rfl := card_eq_zero.mp (show S.card = 0 by omega)
  exact ⟨none,none,by simp⟩

variable [Fintype E] [DecidableEq E]

theorem binary_cut {B : ι → Finset E} {S : Finset ι}
    (h : ∀ i ∈ S, G.CutEdges (B i)) : G.CutEdges (binarySum B S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [binarySum_empty]
    exact ⟨∅,fun e => by simp [cut,between]⟩
  | @insert i S m ih =>
    rw [binarySum_insert m]
    exact G.cuts_closed (h _ (mem_insert_self _ _)) (ih fun j k => h j (mem_insert_of_mem k))

theorem thin_graph {I : Finset (Finset E)} (t : Thin id I) :
    ∃ K : UGraph (Option (Finset E)) E, ∀ B,
      K.vertexCuts (some B) = if B ∈ I then B else ∅ := by
  choose x y f using fun e : E =>
    thin_pair (I.filter (fun B => e ∈ id B)) (t e)
  let K : UGraph (Option (Finset E)) E := ⟨inferInstance,fun e => s(x e,y e)⟩
  refine ⟨K,fun B => ?_⟩
  ext e
  rw [K.mem_vertexCuts (show K.ends e = s(x e,y e) from rfl),← f,mem_filter]
  by_cases b : B ∈ I <;> simp [b]

variable [DecidableEq V]

theorem HasThinBasis.has_dual (t : G.HasThinBasis) : G.HasDual := by
  classical
  obtain ⟨I,b,k⟩ := t
  obtain ⟨K,m⟩ := thin_graph k
  suffices h : G.DualOn K from h.has_dual
  apply dual_of_even
  intro C
  constructor
  · intro h
    obtain ⟨S,⟨s,rfl⟩,_⟩ := b.2 C h
    apply binary_cut
    intro A l
    change K.CutEdges A
    have i : K.vertexCuts (some A) = A := by rw [m,if_pos (s l)]
    exact i ▸ (show K.CutEdges (K.vertexCuts (some A)) from ⟨{some A},fun _ => K.mem_cutFin⟩)
  intro h
  obtain ⟨S,i,rfl⟩ := K.generate_cuts none h
  refine binary_even (I := univ.erase none) ?_ i
  rintro (_|B) l
  · exact ((mem_erase.mp l).1 rfl).elim
  rw [m]
  split
  · exact (G.cycle_degree (b.1 _ (by assumption))).1
  intro v
  simp [degreeOn]

theorem HasDual.thin (h : G.HasDual) : G.HasThinBasis := by
  obtain ⟨n,K,d⟩ := h
  exact d.thin

theorem thin_iff_dual (G : UGraph V E) : G.HasThinBasis ↔ G.HasDual :=
  ⟨HasThinBasis.has_dual,HasDual.thin⟩

theorem maclane_iff_whitney (G : UGraph V E) : G.MacLane ↔ G.Whitney := by
  rw [MacLane,Whitney,G.thin_iff_dual]

end Xu.UGraph
