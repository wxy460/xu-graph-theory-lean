import XuGraph.Chapter01.MaximalInsertion

namespace Xu
open Finset
variable {V E : Type*} {a b c u x : V} {R : E → V → V → Prop}

theorem Chain.IsCycle.vertex_count [DecidableEq V] {p : Chain R a a} (cy : p.IsCycle) :
    #p.vertices.toFinset = p.length := by
  have eq : p.vertices.toFinset = p.vertices.tail.toFinset := by
    ext v
    rw [List.mem_toFinset,List.mem_toFinset]
    exact ⟨cy.mem_tail,List.mem_of_mem_tail⟩
  rw [eq,List.toFinset_card_of_nodup cy.2.1,List.length_tail,p.length_vertices,Nat.add_sub_cancel]

namespace DGraph
variable {D : DGraph V E} {C : D.DirectedWalk c c} {L : D.DirectedWalk a b}
  {T : D.DirectedWalk b a} {J : D.DirectedWalk a u} {P : D.DirectedWalk u b}
  {Q : D.DirectedWalk b a} [DecidableEq V]

def HasBypassPath (C : D.DirectedWalk c c) :=
  ∃ a b x, ∃ L : D.DirectedWalk a b, ∃ T : D.DirectedWalk b a, Bypass C L T x ∧ a ≠ b

theorem MinGap.same_base (h : MinGap C L T x) (no : ¬HasBypassPath C) :
    a = b ∧ T.length = 0 ∧ D.linkSum C.vertices.toFinset x ≤ 2 := by
  have ab : a = b := by_contra fun ne => no ⟨a,b,x,L,T,h.1,ne⟩
  have nd := (h.1.1.support h.1.2.1).2.1
  have zero := Nat.eq_zero_of_not_pos fun p => T.simple_endpoints nd p ab.symm
  exact ⟨ab,zero,by simpa [zero] using h.start_sum⟩

theorem on_ring_bound (s : D.Simple) (h : C.IsCycle) (m : u ∈ C.vertices) :
    D.linkSum C.vertices.toFinset u ≤ 2*(C.length-1) := by
  rw [← h.vertex_count]
  exact linkSum_inside s (List.mem_toFinset.mpr m)

theorem MinGap.circle_count (h : MinGap C L T x) :
    D.linkSum C.vertices.toFinset x ≤ C.length - L.length + 2 := by
  have len : (L.append T).length = C.length := h.1.1.2.1.length_eq
  rw [Chain.append_length] at len
  have := h.start_sum
  omega

theorem Stopped.circle_count (s : D.Simple) (st : Stopped L T J P Q) (h : Bypass C L T x) :
    D.linkSum C.vertices.toFinset u ≤ T.length + J.length + 1 + 2 * (P.length-1) := by
  obtain ⟨_,_,dis,all⟩ := st.2.2.2.1.support h
  have eq : C.vertices.toFinset = Q.vertices.toFinset ∪ P.vertices.dropLast.toFinset := by
    ext v
    simp only [List.mem_toFinset,mem_union,all,or_comm]
  have dj : Disjoint Q.vertices.toFinset P.vertices.dropLast.toFinset :=
    disjoint_left.mpr fun _ m n => dis (List.mem_toFinset.mp n) (List.mem_toFinset.mp m)
  rw [eq,linkSum,sum_union dj]
  exact Nat.add_le_add (st.path_count h) (st.other_count s h)

variable [Fintype V]

theorem MinGap.outside_count (s : D.Simple) (h : MinGap C L T x) (m : u ∈ L.interior) :
    D.linkSum C.vertices.toFinsetᶜ x + D.linkSum C.vertices.toFinsetᶜ u ≤
      2 * (D.order - C.length - 1) := by
  let S := C.vertices.toFinsetᶜ
  have mx : x ∈ S := mem_compl.mpr (List.mem_toFinset.not.mpr h.1.2.2.1)
  have c : #C.vertices.toFinset = C.length := by
    have eq : (L.append T).vertices.toFinset = C.vertices.toFinset := by
      ext v;rw [List.mem_toFinset,List.mem_toFinset,h.1.1.2.2]
    rw [← eq,h.1.1.1.1.vertex_count]
    exact h.1.1.2.1.length_eq
  have eq : #(S.erase x) = D.order - C.length - 1 := by
    rw [card_erase_of_mem mx,card_compl,c];rfl
  have z : D.links x x + D.links u x = 0 := by
    have no := h.nonadjacent m
    rw [Adj,not_or] at no
    rw [links_none (show ¬D.Adj x x from not_or.mpr ⟨no_self s x,no_self s x⟩),
      links_none (show ¬D.Adj u x from not_or.mpr no.symm)]
  have le := sum_le_card_nsmul (S.erase x) (fun y => D.links x y + D.links u y) 2
    (fun y n => h.two_links m (List.mem_toFinset.not.mp (mem_compl.mp (mem_of_mem_erase n))))
  rw [eq,smul_eq_mul,mul_comm] at le
  rw [linkSum,linkSum,← sum_add_distrib,← add_sum_erase S _ mx,z,zero_add]
  exact le

variable [Fintype E]

theorem Stopped.degree_sum (s : D.Simple) (hc : C.LongestCycle) (h : MinGap C L T x)
    (st : Stopped L T J P Q) :
    D.degree x + D.degree u + J.length + 1 ≤ 2 * D.order := by
  have ca := h.start_sum
  have cb := st.circle_count s h.1
  have out := h.outside_count s st.internal
  have low : C.length < D.order := by
    rw [← hc.1.vertex_count,order]
    exact (card_lt_iff_ne_univ _).mpr fun eq =>
      h.1.2.2.1 (List.mem_toFinset.mp (eq.symm ▸ mem_univ x))
  have size : (L.append T).length = C.length := h.1.1.2.1.length_eq
  rw [Chain.append_length] at size
  have len := congrArg Chain.length st.1
  rw [Chain.append_length] at len
  have pos := st.2.2.1
  rw [← linkSum_split s C.vertices.toFinset x,← linkSum_split s C.vertices.toFinset u]
  omega

theorem bondy_thomassen (s : D.Simple) (strong : D.Strong) (hc : C.LongestCycle)
    (short : C.length < D.order) :
    ∃ a u x, ∃ A : D.DirectedWalk a u, ∃ B : D.DirectedWalk u a,
      SameTour C (A.append B) ∧ 0 < A.length ∧ A.length < C.length ∧
      x ∉ C.vertices ∧ D.Arc a x ∧ (∀ v ∈ A.vertices.tail, ¬D.Adj x v) ∧
      D.degree x + D.degree u + A.length + 1 ≤ 2 * D.order := by
  have out : ∃ x, x ∉ C.vertices := by
    by_contra! all
    have eq := Chain.HamiltonCycle.length_eq (p := C) ⟨hc.1,all⟩
    exact short.ne eq
  obtain ⟨a,b,x,L,T,h⟩ := minimum_gap strong hc out
  obtain ⟨u,A,P,Q,st⟩ := h.1.stopped
  have len : (L.append T).length = C.length := h.1.1.2.1.length_eq
  rw [st.1,Chain.append_length,Chain.append_length] at len
  have pos := st.2.2.1
  refine ⟨a,u,x,A,P.append T,?_,st.2.1,by omega,h.1.2.2.1,h.1.2.2.2.1,
    fun v m => h.nonadjacent (st.prefix m),st.degree_sum s hc h⟩
  rw [← Chain.append_assoc,← st.1]
  exact h.1.1

end DGraph
end Xu
