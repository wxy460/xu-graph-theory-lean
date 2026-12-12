import XuGraph.Chapter01.CycleLengths
import XuGraph.Chapter01.Moore

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] (G : UGraph V E) {x y z : V} {r g k : ℕ}

noncomputable def branch (x y : V) (r : ℕ) :=
  univ.filter fun w => ∃ p : G.Walk x w, y ∉ p.vertices ∧ p.length ≤ r

theorem branch_mem (w : V) :
    w ∈ G.branch x y r ↔ ∃ p : G.Walk x w, y ∉ p.vertices ∧ p.length ≤ r := by
  simp [branch]

theorem branch_root (ne : x ≠ y) (r : ℕ) : x ∈ G.branch x y r :=
  (G.branch_mem _).mpr ⟨.nil _,fun m => ne (List.mem_singleton.mp m).symm,Nat.zero_le _⟩

theorem branch_avoids (x y : V) (r : ℕ) : y ∉ G.branch x y r := by
  intro m
  obtain ⟨p,out,_⟩ := (G.branch_mem _).mp m
  exact out p.end_mem

private theorem common_walk {a b w : V} (u : w ∈ G.branch x a r) (v : w ∈ G.branch y b r) :
    ∃ q : G.Walk x y, q.Simple ∧ q.length ≤ 2*r ∧
      (a = b → a ∉ q.vertices) ∧
      ∀ e, G.Inc e a → G.Inc e b → e ∉ q.edges := by
  obtain ⟨l,al,len⟩ := (G.branch_mem _).mp u
  obtain ⟨p,bp,leng⟩ := (G.branch_mem _).mp v
  let t := p.reverse (fun _ _ _ h => h.trans Sym2.eq_swap)
  have bt : b ∉ t.vertices := by unfold t;rw [Chain.reverse_vertices,List.mem_reverse];exact bp
  obtain ⟨q,hq,sub,ed⟩ := (l.append t).erase_repetitions
  refine ⟨q,hq,?_,?_,?_⟩
  · have le : q.length ≤ (l.append t).length := ed.length_le
    have eq : t.length = p.length := by
      unfold t
      rw [Chain.length,Chain.reverse_edges,List.length_reverse]
      rfl
    rw [Chain.append_length,eq] at le
    omega
  · rintro rfl m
    exact ((l.mem_append t _).mp (sub.subset m)).elim al bt
  intro e ea eb m
  have inside := ed.subset m
  rw [Chain.append_edges,List.mem_append] at inside
  exact inside.elim (fun f => al (l.vertex_of_edge (ends := G.ends) (fun _ _ _ h => h) f ea))
    (fun f => bt (t.vertex_of_edge (ends := G.ends) (fun _ _ _ h => h) f eb))

theorem sibling_branches (a : G.Adj x y) (b : G.Adj x z) (ne : y ≠ z)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r+2 < g) :
    Disjoint (G.branch y x r) (G.branch z x r) := by
  refine Finset.disjoint_left.mpr fun _ l m => ?_
  obtain ⟨q,nd,len,out,_⟩ := G.common_walk l m
  have cyc := G.chord_cycle q nd ne (out rfl) a b
  have := ENat.coe_le_coe.mp (hg.trans (Chain.girth_le cyc))
  omega

theorem opposite_branches (a : G.Adj x y)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r+1 < g) :
    Disjoint (G.branch x y r) (G.branch y x r) := by
  refine Finset.disjoint_left.mpr fun _ l m => ?_
  obtain ⟨q,nd,len,_,out⟩ := G.common_walk l m
  obtain ⟨e,he⟩ := G.adj_symm a
  have miss := out e (by rw [Inc,he];simp) (by rw [Inc,he];simp)
  have trail := (q.simple_path (ends := G.ends) (fun _ _ _ h => h) nd).1
  have cyc : Chain.CycleLength G.step (q.length+1) :=
    ⟨y,.cons e he q,⟨Nat.succ_pos _,nd,List.nodup_cons.mpr ⟨miss,trail⟩⟩,rfl⟩
  have := ENat.coe_le_coe.mp (hg.trans (Chain.girth_le cyc))
  omega

theorem child_branch (s : G.Simple) (a : G.Adj x y) (b : G.Adj x z) (ne : y ≠ z)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r+2 < g) :
    G.branch z x r ⊆ G.branch x y (r+1) := by
  have xy : x ≠ y := (show (G.toSimpleGraph s).Adj x y from a).ne
  have out := Finset.disjoint_left.mp (G.sibling_branches a b ne hg small) (G.branch_root xy.symm r)
  intro w m
  obtain ⟨p,no,len⟩ := (G.branch_mem _).mp m
  have away : y ∉ p.vertices := by
    intro inside
    obtain ⟨l,t,rfl⟩ := p.split_vertex inside
    rw [Chain.append_length] at len
    exact out ((G.branch_mem _).mpr ⟨l,fun h => no ((l.sub_append t).1.subset h),by omega⟩)
  obtain ⟨e,he⟩ := b
  exact (G.branch_mem _).mpr ⟨.cons e he p,fun h => (List.mem_cons.mp h).elim xy.symm away,
    Nat.succ_le_succ len⟩

variable [DecidableEq V]

theorem branch_union (x : V) (T : Finset V) (sub : T ⊆ G.lastSet x)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r+2 < g) :
    #(insert x (T.biUnion (fun z => G.branch z x r))) =
      (∑ z ∈ T, #(G.branch z x r)) + 1 := by
  rw [card_insert_of_notMem,card_biUnion]
  · intro y hy z hz ne
    exact G.sibling_branches (mem_filter.mp (sub hy)).2 (mem_filter.mp (sub hz)).2 ne hg small
  intro m
  obtain ⟨z,_,bad⟩ := mem_biUnion.mp m
  exact G.branch_avoids z x r bad

variable [Fintype E]

theorem branch_bound (s : G.Simple) (reg : G.Regular k) (a : G.Adj x y)
    (hg : (g : ℕ∞) ≤ Chain.girth G.step) (small : 2*r < g) :
    (∑ i ∈ range (r+1), (k-1)^i) ≤ #(G.branch x y r) := by
  have xy : x ≠ y := (show (G.toSimpleGraph s).Adj x y from a).ne
  induction r generalizing x y with
  | zero => simpa using card_pos.mpr (show (G.branch x y 0).Nonempty from ⟨x,G.branch_root xy _⟩)
  | succ r ih =>
    have b : 2*r+2 < g := by omega
    let T := (G.lastSet x).erase y
    have sub : T ⊆ G.lastSet x := erase_subset _ _
    have ct : #T = k-1 := by
      unfold T
      rw [card_erase_of_mem (show y ∈ G.lastSet x from mem_filter.mpr ⟨mem_univ _,a⟩),G.lastSet_card s,reg]
    have inside : insert x (T.biUnion fun z => G.branch z x r) ⊆ G.branch x y (r+1) := by
      refine insert_subset (G.branch_root xy _) ?_
      intro w m
      obtain ⟨z,hz,zm⟩ := mem_biUnion.mp m
      exact G.child_branch s a (mem_filter.mp (sub hz)).2 (mem_erase.mp hz).1.symm hg b zm
    refine le_trans ?_ (card_le_card inside)
    rw [G.branch_union x T sub hg b,geom_sum_succ]
    apply Nat.succ_le_succ
    have lo (z : V) (hz : z ∈ T) : (∑ i ∈ range (r+1), (k-1)^i) ≤ #(G.branch z x r) := by
      have xz : (G.toSimpleGraph s).Adj x z := (mem_filter.mp (sub hz)).2
      exact ih (G.adj_symm xz) (by omega) xz.ne.symm
    simpa only [smul_eq_mul,ct] using card_nsmul_le_sum T _ _ lo

end Xu.UGraph
