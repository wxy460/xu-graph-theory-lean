import XuGraph.Chapter01.BondyChvatal
import Mathlib.Tactic.Linarith

namespace Xu
open Finset SimpleGraph UGraph
open scoped Classical

theorem Chain.split_pred {V E : Type*} {R : E → V → V → Prop} {x y z : V} [DecidableEq V]
    (p : Chain R x y) (f : V → Prop) [DecidablePred f] (hz : z ∈ p.predecessors f) :
    ∃ w e, ∃ h : R e z w, f w ∧ ∃ l : Chain R x z, ∃ r : Chain R w y,
      p = l.append (.cons e h r) := by
  induction p with
  | nil => simp [predecessors] at hz
  | @cons a b c e h p ih =>
    by_cases first : f b ∧ z = a
    · obtain ⟨fb,rfl⟩ := first
      exact ⟨b,e,h,fb,.nil _,p,rfl⟩
    have later : z ∈ p.predecessors f := by
      rw [predecessors] at hz
      split at hz
      next fb => exact (mem_insert.mp hz).resolve_left (fun eq => first ⟨fb,eq⟩)
      next => exact hz
    obtain ⟨w,d,r,fw,l,q,eq⟩ := ih later
    subst p
    exact ⟨w,d,r,fw,.cons e h l,q,rfl⟩

namespace Hamilton
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y : V} {c : V → Bool} {n : ℕ}

def BalancedSides (c : V → Bool) (n : ℕ) := ∀ b, #{v | c v = b} = n
def CrossEdges (G : SimpleGraph V) (c : V → Bool) := ∀ ⦃a b⦄, G.Adj a b → c a ≠ c b
def CrossBound (G : SimpleGraph V) (c : V → Bool) (n : ℕ) :=
  ∀ a b, c a ≠ c b → ¬G.Adj a b → n < G.degree a + G.degree b

theorem BalancedSides.total (b : BalancedSides c n) : Fintype.card V = 2*n := by
  have eq := card_filter_add_card_filter_not (s := univ) (fun v => c v = true)
  simp only [Bool.not_eq_true,card_univ] at eq
  rw [b true,b false] at eq
  omega

variable [Nonempty V]

theorem cross_rotate (k : 2 ≤ n) (b : BalancedSides c n) (parts : CrossEdges G c)
    (op : c x ≠ c y) (high : n < G.degree x + G.degree y)
    (path : Chain.HamiltonPath (asGraph G).step x y) : HasCycle G := by
  let A := asGraph G
  have col : ∀ u v, A.Adj u v → c u ≠ c v :=
    fun u v h => parts ((asGraph_adj G u v).mp h)
  obtain ⟨p,⟨_,all⟩,nd⟩ := path
  have hm := p.max_of_cover nd all
  obtain ⟨l,r⟩ := A.endpoint_sets (asGraph_simple G) p hm
  rw [asGraph_degree] at l r
  have sub : A.firstSet p ∪ A.lastSet y ⊆ univ.filter (fun v : V => c v = c x) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have same : ∀ a b d : Bool, a ≠ d → b ≠ d → a = b := by decide
    rcases mem_union.mp hz with m|m
    · obtain ⟨w,e,h,a,_⟩ := p.split_pred (A.Adj x) m
      have f := col z w ⟨e,h⟩
      have g := col x w a
      exact same _ _ _ f g
    have f := col y z (mem_filter.mp m).2
    exact same _ _ _ f.symm op
  have hit : ¬Disjoint (A.firstSet p) (A.lastSet y) := by
    intro dis
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,l,r,b (c x)] at le
    omega
  obtain ⟨z,hz,hzy⟩ := not_disjoint_iff.mp hit
  obtain ⟨w,xw,l,r,eq⟩ := p.predecessors_split (A.Adj x) hz
  obtain ⟨e,he⟩ := A.adj_symm (mem_filter.mp hzy).2
  let q := l.append (.cons e he (r.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))))
  have perm : q.vertices.Perm p.vertices := by
    unfold q
    rw [Chain.splice_vertices,Chain.reverse_vertices,eq]
    exact List.Perm.append (.refl _) (List.reverse_perm _)
  have hn : 3 ≤ Fintype.card V := by rw [b.total];omega
  exact A.close_span hn q (perm.nodup_iff.mpr nd) (fun v => perm.mem_iff.mpr (all v)) (A.adj_symm xw)

theorem balanced_ore (k : 2 ≤ n) (b : BalancedSides c n) (parts : CrossEdges G c)
    (high : CrossBound G c n) : HasCycle G := by
  by_contra no
  let S := {H : SimpleGraph V | G ≤ H ∧ CrossEdges H c ∧ ¬HasCycle H}
  obtain ⟨H,⟨le,part,bad⟩,max⟩ := S.toFinite.exists_maximal ⟨G,le_rfl,parts,no⟩
  have hn : 3 ≤ Fintype.card V := by rw [b.total];omega
  have full (a d : V) (op : c a ≠ c d) : H.Adj a d := by
    by_contra miss
    have ne : a ≠ d := fun e => op (congrArg c e)
    have new : CrossEdges (H ⊔ edge a d) c := by
      intro u v adj
      rcases (sup_adj ..).mp adj with h|h
      · exact part h
      rcases (edge_adj ..).mp h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
      · exact op
      exact op.symm
    have ham : HasCycle (H ⊔ edge a d) := by
      by_contra fail
      have sub : H ⊔ edge a d ≤ H := max ⟨le.trans le_sup_left,new,fail⟩ le_sup_left
      exact miss (sub ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))))
    have sum := (high a d op (fun h => miss (le h))).trans_le
      (add_le_add (degree_le_of_le le) (degree_le_of_le le))
    exact bad (cross_rotate k b part op sum ((asGraph H).cut_added_edge bad (add_edge hn ham)))
  have low (v : V) : n ≤ H.degree v := by
    have sub : univ.filter (fun w : V => c w = !(c v)) ⊆ H.neighborFinset v := by
      intro w m
      apply (H.mem_neighborFinset v w).mpr
      apply full
      have e := (mem_filter.mp m).2
      simp [e]
    have h := card_le_card sub
    rwa [b _,card_neighborFinset_eq_degree] at h
  apply bad
  apply ore hn
  intro u v _ _
  rw [b.total,two_mul]
  exact Nat.add_le_add (low u) (low v)

theorem balanced_degree (k : 2 ≤ n) (b : BalancedSides c n) (parts : CrossEdges G c)
    (high : n < 2*G.minDegree) : HasCycle G := by
  apply balanced_ore k b parts
  intro x y _ _
  rw [two_mul] at high
  exact high.trans_le (add_le_add (G.minDegree_le_degree x) (G.minDegree_le_degree y))

omit [Nonempty V] in
theorem cross_size (b : BalancedSides c n) (parts : CrossEdges G c) (op : c x ≠ c y) :
    #G.edgeFinset ≤ G.degree x + G.degree y + (n-1)*(n-1) := by
  let X := (univ.filter (fun v => c v = c x)).erase x
  let Y := (univ.filter (fun v => c v = c y)).erase y
  let W := (X ×ˢ Y).image (fun e => s(e.1,e.2))
  have lin : ∀ a d u v : Bool, a ≠ d → u ≠ v → (u = a ∧ v = d) ∨ (v = a ∧ u = d) := by
    decide
  have sub : G.edgeFinset ⊆ G.incidenceFinset x ∪ G.incidenceFinset y ∪ W := by
    intro e m
    rw [mem_union,mem_union,incidenceFinset_eq_filter,incidenceFinset_eq_filter]
    by_cases l : x ∈ e
    · exact .inl (.inl (mem_filter.mpr ⟨m,l⟩))
    by_cases r : y ∈ e
    · exact .inl (.inr (mem_filter.mpr ⟨m,r⟩))
    right
    induction e using Sym2.inductionOn with
    | _ u v =>
      have diff := parts (G.mem_edgeSet.mp (mem_edgeFinset.mp m))
      rw [Sym2.mem_iff,not_or] at l r
      rcases lin _ _ _ _ op diff with ⟨a,d⟩|⟨a,d⟩
      · exact mem_image.mpr ⟨(u,v),mem_product.mpr
          ⟨mem_erase.mpr ⟨Ne.symm l.1,mem_filter.mpr ⟨mem_univ _,a⟩⟩,
            mem_erase.mpr ⟨Ne.symm r.2,mem_filter.mpr ⟨mem_univ _,d⟩⟩⟩,rfl⟩
      exact mem_image.mpr ⟨(v,u),mem_product.mpr
        ⟨mem_erase.mpr ⟨Ne.symm l.2,mem_filter.mpr ⟨mem_univ _,a⟩⟩,
          mem_erase.mpr ⟨Ne.symm r.1,mem_filter.mpr ⟨mem_univ _,d⟩⟩⟩,Sym2.eq_swap ..⟩
  have first := card_union_le (G.incidenceFinset x) (G.incidenceFinset y)
  rw [card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree] at first
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add first ?_))
  have size (z : V) : #((univ.filter (fun v => c v = c z)).erase z) = n-1 := by
    rw [card_erase_of_mem (show z ∈ univ.filter (fun v => c v = c z) by simp),b _]
  exact card_image_le.trans (by rw [card_product,size x,size y])

theorem balanced_edges (k : 2 ≤ n) (b : BalancedSides c n) (parts : CrossEdges G c)
    (many : n^2 - n + 1 < #G.edgeFinset) : HasCycle G := by
  apply balanced_ore k b parts
  intro x y op _
  have le := cross_size b parts op
  have eq : (n-1)*(n-1) + n = n^2 - n + 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have a : (m+1)^2 = m*m + m + (m+1) := by ring
    rw [a,Nat.add_sub_cancel]
    omega
  omega

end Hamilton
end Xu
