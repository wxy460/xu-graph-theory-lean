import XuGraph.Chapter01.DirectedBypass

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} {a b c x y u v : V} {D : DGraph V E} {S : Finset V}
  {C : D.DirectedWalk c c} {L : D.DirectedWalk a b} {T : D.DirectedWalk b a}

noncomputable def links (D : DGraph V E) (x y : V) :=
  (if D.Arc x y then 1 else 0) + (if D.Arc y x then 1 else 0)

noncomputable def linkSum (D : DGraph V E) (S : Finset V) (x : V) := ∑ y ∈ S, D.links x y

theorem links_le (D : DGraph V E) (x y : V) : D.links x y ≤ 2 := by
  unfold links
  split_ifs <;> decide

theorem links_none (h : ¬D.Adj x y) : D.links x y = 0 := by
  rw [Adj,not_or] at h
  simp [links,h.1,h.2]

theorem no_self (s : D.Simple) (v : V) : ¬D.Arc v v := by
  rintro ⟨e,h⟩
  apply s.1 e
  simp [Loop,tail,head,h]

theorem linkSum_le (D : DGraph V E) (S : Finset V) (x : V) :
    D.linkSum S x ≤ 2 * #S := by
  simpa [smul_eq_mul,mul_comm,linkSum] using
    sum_le_card_nsmul S (D.links x) 2 (fun y _ => D.links_le x y)

theorem linkSum_inside [DecidableEq V] (s : D.Simple) (m : x ∈ S) :
    D.linkSum S x ≤ 2 * (#S-1) := by
  have le := D.linkSum_le (S.erase x) x
  have eq : D.links x x = 0 := links_none (not_or.mpr ⟨no_self s x,no_self s x⟩)
  rw [card_erase_of_mem m] at le
  unfold linkSum at le ⊢
  rwa [← add_sum_erase S (D.links x) m,eq,zero_add]

theorem linkSum_mono {T' : Finset V} (sub : S ⊆ T') (D : DGraph V E) (x : V) :
    D.linkSum S x ≤ D.linkSum T' x := by
  unfold linkSum
  exact sum_le_sum_of_subset_of_nonneg sub (by intros;omega)

theorem in_card [Fintype E] [Fintype V] [DecidableEq V] (s : D.Simple) (x : V) :
    D.inDegree x = #{y | D.Arc y x} := by
  rw [← (D.reverse_degrees x).1,D.reverse.out_card (D.reverse_simple s)]
  congr 1
  ext y
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ => exists_congr fun _ => D.reverse_step

theorem linkSum_degree [Fintype E] [Fintype V] [DecidableEq V] (s : D.Simple) (x : V) :
    D.linkSum univ x = D.degree x := by
  simp only [linkSum,links,sum_add_distrib,← card_filter,degree,D.out_card s,in_card s]

theorem linkSum_split [Fintype E] [Fintype V] [DecidableEq V] (s : D.Simple)
    (S : Finset V) (x : V) : D.linkSum S x + D.linkSum Sᶜ x = D.degree x := by
  rw [← linkSum_degree s,linkSum,linkSum,linkSum,sum_add_sum_compl]

def ExtendsBy (P : D.DirectedWalk a b) (x : V) :=
  ∃ Q : D.DirectedWalk a b, Q.vertices.Perm (x :: P.vertices)

variable [DecidableEq V]

theorem insert_bound (p : D.DirectedWalk a b) (nd : p.Simple) (no : ¬ExtendsBy p x) :
    D.linkSum p.vertices.toFinset x ≤ p.length + 2 := by
  let A := p.predecessors (D.Arc x)
  let B := p.vertices.toFinset.filter (fun v => D.Arc v x)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro u hu m
    obtain ⟨v,⟨e,ev⟩,l,r,eq⟩ := p.predecessors_split (D.Arc x) hu
    obtain ⟨d,du⟩ := (mem_filter.mp m).2
    apply no
    refine ⟨l.append (.cons d du (.cons e ev r)),?_⟩
    rw [Chain.splice_vertices,Chain.vertices,eq]
    exact List.perm_middle ..
  have sub : A ∪ B ⊆ p.vertices.toFinset := union_subset (p.predecessors_sub _) (filter_subset ..)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,p.support_size nd] at le
  have a : #A + (if D.Arc x a then 1 else 0) = #(p.vertices.toFinset.filter (D.Arc x)) :=
    p.predecessors_count _ nd
  rw [linkSum]
  simp only [links,sum_add_distrib,← card_filter]
  change #((p.vertices.toFinset).filter (D.Arc x)) + #B ≤ p.length + 2
  rw [← a]
  split <;> omega

theorem MinGap.two_links (h : MinGap C L T x) (m : u ∈ L.interior) (out : y ∉ C.vertices) :
    D.links x y + D.links u y ≤ 2 := by
  obtain ⟨f,g⟩ := h.outer_arcs m out
  unfold links
  split_ifs <;> first | decide | tauto

theorem MinGap.no_extend (h : MinGap C L T x) : ¬ExtendsBy T x := by
  rintro ⟨q,perm⟩
  obtain ⟨same,pos,out,_⟩ := h.1
  obtain ⟨nd,nt,dis,cover⟩ := same.support pos
  have len := perm.length_eq
  rw [q.length_vertices,List.length_cons,T.length_vertices] at len
  have simple : (L.append q).vertices.tail.Nodup := by
    rw [Chain.gap_tail _ _ pos,List.nodup_append]
    refine ⟨nd,perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun m => out ((cover x).mpr (.inr m)),nt⟩),?_⟩
    intro v m w n eq
    subst w
    rcases List.mem_cons.mp (perm.mem_iff.mp n) with rfl|mv
    · exact out ((cover _).mpr (.inl m))
    exact dis m mv
  have cy := D.directed_cycle (L.append q) (by rw [Chain.append_length];omega) simple
  have le := same.1.2 _ ⟨a,L.append q,cy,rfl⟩
  change (L.append q).length ≤ (L.append T).length at le
  rw [Chain.append_length,Chain.append_length] at le
  omega

theorem MinGap.start_sum (h : MinGap C L T x) :
    D.linkSum C.vertices.toFinset x ≤ T.length + 2 := by
  obtain ⟨_,nt,_,all⟩ := h.1.1.support h.1.2.1
  refine le_trans (le_of_eq ?_) (insert_bound T nt h.no_extend)
  symm
  apply sum_subset
  · intro u m
    exact List.mem_toFinset.mpr ((all u).mpr (.inr (List.mem_toFinset.mp m)))
  intro u mu n
  exact links_none (h.nonadjacent (((all u).mp (List.mem_toFinset.mp mu)).resolve_right
    (List.mem_toFinset.not.mp n)))

end Xu.DGraph
