import XuGraph.Chapter01.DirectedInsertion

namespace Xu.DGraph
open Finset
variable {V E : Type*} {D : DGraph V E} {a b c u x : V}
  {C : D.DirectedWalk c c} {L : D.DirectedWalk a b} {T : D.DirectedWalk b a}

def Remainder (L : D.DirectedWalk a b) (T : D.DirectedWalk b a)
    (P : D.DirectedWalk u b) (Q : D.DirectedWalk b a) :=
  (P.vertices.dropLast ++ Q.vertices).Perm (L.append T).vertices.tail

def Stopped (L : D.DirectedWalk a b) (T : D.DirectedWalk b a)
    (J : D.DirectedWalk a u) (P : D.DirectedWalk u b) (Q : D.DirectedWalk b a) :=
  L = J.append P ∧ 0 < J.length ∧ 0 < P.length ∧
  Remainder L T P Q ∧ ¬ExtendsBy Q u

variable [DecidableEq V] {P : D.DirectedWalk u b} {Q : D.DirectedWalk b a}
  {J : D.DirectedWalk a u}

omit [DecidableEq V] in
theorem Remainder.count (r : Remainder L T P Q) :
    P.length + (Q.length + 1) = L.length + T.length := by
  have h := List.Perm.length_eq r
  rwa [List.length_append,List.length_dropLast,List.length_tail,P.length_vertices,
    Q.length_vertices,Chain.length_vertices,Chain.append_length,Nat.add_sub_cancel,
    Nat.add_sub_cancel] at h

theorem Remainder.support (r : Remainder L T P Q) (h : Bypass C L T x) :
    P.vertices.dropLast.Nodup ∧ Q.Simple ∧ List.Disjoint P.vertices.dropLast Q.vertices ∧
    ∀ v, v ∈ C.vertices ↔ v ∈ P.vertices.dropLast ∨ v ∈ Q.vertices := by
  have nd := (List.Perm.nodup_iff r).mpr h.1.1.1.2.1
  refine ⟨nd.of_append_left,nd.of_append_right,nd.disjoint,fun v => ?_⟩
  rw [← h.1.2.2,← List.mem_append,(List.Perm.mem_iff r)]
  exact ⟨h.1.1.1.mem_tail,List.mem_of_mem_tail⟩

theorem Remainder.positive (r : Remainder L T P Q) (h : Bypass C L T x) : 0 < P.length := by
  obtain ⟨_,nd,_,all⟩ := r.support h
  have le := h.bound Q nd fun v m => (all v).mpr (.inr m)
  have len : (L.append T).length = C.length := h.1.2.1.length_eq
  rw [Chain.append_length] at len
  have size := r.count
  omega

theorem Bypass.stop (h : Bypass C L T x) (start : L = J.append P)
    (pos : 0 < J.length) (r : Remainder L T P Q) :
    ∃ z, ∃ A : D.DirectedWalk a z, ∃ B : D.DirectedWalk z b, ∃ H : D.DirectedWalk b a,
      Stopped L T A B H := by
  induction P with
  | nil => exact (Nat.lt_irrefl 0 (r.positive h)).elim
  | @cons u v b e s p ih =>
    by_cases can : ExtendsBy Q u
    · obtain ⟨q,perm⟩ := can
      have next : Remainder L T p q := by
        unfold Remainder at r ⊢
        have ne : p.vertices ≠ [] := by cases p <;> simp [Chain.vertices]
        rw [Chain.vertices,List.dropLast_cons_of_ne_nil ne,List.cons_append] at r
        exact ((List.Perm.append (.refl _) perm).trans (List.perm_middle ..)).trans r
      exact ih (J := J.snoc e s) (Q := q) h (by rwa [Chain.snoc_append])
        (by rw [Chain.snoc,Chain.append_length];omega) next
    exact ⟨u,J,_,Q,start,pos,r.positive h,r,can⟩

theorem Bypass.stopped (h : Bypass C L T x) :
    ∃ z, ∃ A : D.DirectedWalk a z, ∃ B : D.DirectedWalk z b, ∃ H : D.DirectedWalk b a,
      Stopped L T A B H := by
  cases L with
  | nil => exact (Nat.lt_irrefl 0 h.2.1).elim
  | @cons a z b e s p =>
    apply h.stop (J := .cons e s (.nil z)) (P := p) (Q := T) rfl (Nat.succ_pos _)
    unfold Remainder
    rw [Chain.gap_tail _ _ h.2.1]
    exact .refl _

omit [DecidableEq V] in
theorem Stopped.prefix (st : Stopped L T J P Q) : J.vertices.tail ⊆ L.interior := by
  have ne : P.vertices.tail ≠ [] := by
    intro eq
    have l := congrArg List.length eq
    rw [List.length_tail,P.length_vertices,List.length_nil] at l
    have := st.2.2.1
    omega
  rw [st.1,Chain.interior,Chain.tail_append,List.dropLast_append_of_ne_nil ne]
  exact List.subset_append_left _ _

omit [DecidableEq V] in
theorem Stopped.internal (st : Stopped L T J P Q) : u ∈ L.interior := by
  apply st.prefix
  rw [J.last_of_tail st.2.1]
  exact List.mem_append_right _ List.mem_cons_self

theorem Stopped.path_count (st : Stopped L T J P Q) (h : Bypass C L T x) :
    D.linkSum Q.vertices.toFinset u ≤ T.length + J.length + 1 := by
  have bound := insert_bound Q (st.2.2.2.1.support h).2.1 st.2.2.2.2
  have size := st.2.2.2.1.count
  have eq := congrArg Chain.length st.1
  rw [Chain.append_length] at eq
  omega

theorem Stopped.other_count (s : D.Simple) (st : Stopped L T J P Q) (h : Bypass C L T x) :
    D.linkSum P.vertices.dropLast.toFinset u ≤ 2*(P.length-1) := by
  have m : u ∈ P.vertices.dropLast := by rw [P.first_of_drop st.2.2.1];exact List.mem_cons_self
  have le := linkSum_inside s (List.mem_toFinset.mpr m)
  rwa [List.toFinset_card_of_nodup (st.2.2.2.1.support h).1,List.length_dropLast,
    P.length_vertices,Nat.add_sub_cancel] at le

end Xu.DGraph
