import XuGraph.Chapter02.TreeDegrees
import XuGraph.Chapter02.CutSize

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y z : V} {e : E}

theorem edge_forced (h : G.Forest) (p : G.Walk x y)
    (a : G.ends e = s(x,z)) (m : z ∈ p.vertices) : e ∈ p.edges := by
  obtain ⟨l,_,_,_,eq⟩ := p.split_at m
  rw [eq]
  exact List.mem_append_left _ ((G.essential_iff a).mp (G.forest_iff_essential.mp h _) l)

theorem first_neighbor (h : G.Forest) (p : G.Walk x y) (hm : p.MaximalLength)
    (a : G.ends e = s(x,z)) : p.edges.head? = some e := by
  have m := p.prev_mem hm (a.trans (Sym2.eq_swap ..))
  have n := G.edge_forced h p a m
  cases p with
  | nil => exact (List.not_mem_nil n).elim
  | cons f r q =>
    rcases List.mem_cons.mp n with rfl|t
    · rfl
    have u := q.vertex_of_edge (ends := G.ends) (fun _ _ _ b => b) t
      (show x ∈ G.ends e by rw [a];simp)
    exact ((List.nodup_cons.mp hm.1).1 u).elim

variable [Fintype V] [Fintype E] [DecidableEq V] [Nontrivial V]

theorem longest_start_leaf (h : G.Tree) (p : G.Walk x y) (hm : p.MaximalLength) :
    G.degree x = 1 := by
  classical
  refine le_antisymm ?_ (G.tree_degree_positive h x)
  rw [← G.lastSet_card (G.forest_simple h.2)]
  apply card_le_one.mpr
  intro u m v n
  obtain ⟨a,r⟩ := (mem_filter.mp m).2
  obtain ⟨b,t⟩ := (mem_filter.mp n).2
  obtain rfl := Option.some.inj ((G.first_neighbor h.2 p hm r).symm.trans
    (G.first_neighbor h.2 p hm t))
  rcases Sym2.eq_iff.mp (r.symm.trans t) with ⟨_,eq⟩|⟨l,g⟩
  · exact eq
  exact g.trans l

theorem longest_leaves (h : G.Tree) (p : G.Walk x y) (hm : p.MaximalLength) :
    G.degree x = 1 ∧ G.degree y = 1 := by
  have sym : ∀ ⦃e a b⦄, G.step e a b → G.step e b a := fun _ _ _ r => r.trans (Sym2.eq_swap ..)
  exact ⟨G.longest_start_leaf h p hm,G.longest_start_leaf h _ (p.reverse_max sym hm)⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem longest_distinct (h : G.Tree) (p : G.Walk x y) (hm : p.MaximalLength) : x ≠ y := by
  obtain ⟨v,n⟩ := exists_ne x
  obtain ⟨q,t⟩ := (G.path_iff_reach _ _).mpr (h.1 x v)
  have pos : 0 < q.length := Nat.pos_of_ne_zero fun eq => n (q.zero_endpoints eq).symm
  exact p.simple_endpoints hm.1 (pos.trans_le (hm.2 q (G.forest_trail h.2 q t.1)))

theorem tree_is_path (h : G.Tree) (le : ∀ v, G.degree v ≤ 2) :
    ∃ x y, ∃ p : G.Walk x y, p.Simple ∧ (∀ v, v ∈ p.vertices) ∧ ∀ e, e ∈ p.edges := by
  classical
  obtain ⟨u,v,p,hm⟩ := Chain.maximum G.vertices G.step
  have ne := G.longest_distinct h p hm
  have leaves := G.longest_leaves h p hm
  let S := p.vertices.toFinset
  have tr := (p.simple_path (ends := G.ends) (fun _ _ _ r => r) hm.1).1
  have count : S.card = p.length + 1 := p.support_size hm.1
  have sub : p.edges.toFinset ⊆ G.internalEdges S := by
    intro a m
    obtain ⟨i,j,l,k,r,_⟩ := p.endpoints_of_edge (ends := G.ends) (fun _ _ _ b => b)
      (List.mem_toFinset.mp m)
    exact (G.internal_ends S r).mpr ⟨List.mem_toFinset.mpr l,List.mem_toFinset.mpr k⟩
  have lower := card_le_card sub
  rw [List.toFinset_card_of_nodup tr] at lower
  change p.length ≤ _ at lower
  have left : u ∈ S := List.mem_toFinset.mpr p.start_mem
  have right : v ∈ S := List.mem_toFinset.mpr p.end_mem
  have high : ∑ w ∈ S, (G.degree w + (if w = u then 1 else 0) +
      (if w = v then 1 else 0)) ≤ ∑ _w ∈ S, 2 := by
    apply sum_le_sum
    intro w _
    by_cases a : w = u
    · simp [a,ne,leaves.1]
    by_cases b : w = v
    · simp [b,ne.symm,leaves.2]
    simpa [a,b] using le w
  rw [sum_add_distrib,sum_add_distrib,G.cut_degree_sum S,sum_const,smul_eq_mul] at high
  simp only [sum_ite_eq',if_pos left,if_pos right] at high
  have all (w : V) : w ∈ p.vertices := by
    by_contra n
    obtain ⟨a,m⟩ := G.connected_iff_cut.mp h.1 (↑S) ⟨u,left⟩
      ⟨w,fun t => n (List.mem_toFinset.mp t)⟩
    have pos := card_pos.mpr (show (G.cutFin S).Nonempty from ⟨a,G.mem_cutFin.mpr m⟩)
    omega
  have eq : p.edges.toFinset = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,List.toFinset_card_of_nodup tr]
    have top : S = univ := eq_univ_of_forall fun w => List.mem_toFinset.mpr (all w)
    rw [top,card_univ] at count
    have size : Fintype.card E + 1 = Fintype.card V := (G.tree_size.mp h).2
    change Fintype.card E ≤ p.length
    omega
  exact ⟨u,v,p,hm.1,all,fun a => List.mem_toFinset.mp (by rw [eq];exact mem_univ _)⟩

theorem two_leaves_path (h : G.Tree) (two : (G.degreeClass 1).card = 2) :
    ∃ x y, ∃ p : G.Walk x y, p.Simple ∧ (∀ v, v ∈ p.vertices) ∧ ∀ e, e ∈ p.edges :=
  G.tree_is_path h fun v => (G.degree_le_leaves h v).trans_eq two

end Xu.UGraph
