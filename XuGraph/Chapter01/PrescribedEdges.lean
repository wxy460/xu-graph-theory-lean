import XuGraph.Chapter01.HamiltonBipartite
import XuGraph.Chapter01.HamiltonDensity

namespace Xu
open Finset SimpleGraph
open scoped Classical
variable {V E : Type*} {x y z w : V} {e : E} {R : E → V → V → Prop}

namespace Chain

def origin [DecidableEq E] : {x y : V} → Chain R x y → E → V
  | a,_,.nil _,_ => a
  | a,_,.cons f _ p,d => if d = f then a else p.origin d

theorem origin_at [DecidableEq E] (l : Chain R x z) (r : Chain R w y) (s : R e z w)
    (t : (l.append (.cons e s r)).Trail) : (l.append (.cons e s r)).origin e = z := by
  induction l with
  | nil => simp [append,origin]
  | cons f a l ih =>
    have h := List.nodup_cons.mp t
    have ne : e ≠ f := by
      rintro rfl
      apply h.1
      rw [append_edges,edges]
      exact List.mem_append_right _ List.mem_cons_self
    rw [append,origin,if_neg ne]
    exact ih s h.2

theorem open_cycle [Fintype V] {p : Chain R x x} (h : p.HamiltonCycle) (m : e ∈ p.edges) :
    ∃ a b, R e b a ∧ ∃ q : Chain R a b, q.Simple ∧ (∀ v, v ∈ q.vertices) ∧
      (e :: q.edges).Perm p.edges := by
  obtain ⟨a,b,s,l,r,rfl⟩ := p.split_step m
  let q := r.append l
  have perm : (e :: q.edges).Perm (l.append (.cons e s r)).edges := by
    unfold q
    rw [append_edges,append_edges,edges]
    exact List.perm_append_comm (l₁ := e :: r.edges) (l₂ := l.edges)
  have all (v : V) : v ∈ q.vertices := by
    have k := h.2 v
    rw [splice_vertices,List.mem_append] at k
    exact (mem_append ..).mpr k.symm
  exact ⟨b,a,s,q,q.simple_of_cover all (perm.length_eq.trans h.length_eq),all,perm⟩

end Chain
namespace Hamilton

abbrev pairStep (e : Sym2 V) (x y : V) := e = s(x,y)
abbrev OrderWalk (x y : V) := Chain pairStep x y

def Uses (G : SimpleGraph V) (p : OrderWalk x y) := ∀ e ∈ p.edges, e ∈ G.edgeSet
def Keeps (F : Finset (Sym2 V)) (p : OrderWalk x y) := ∀ e ∈ F, e ∈ p.edges

def Through (G : SimpleGraph V) (F : Finset (Sym2 V)) :=
  ∃ a, ∃ p : OrderWalk a a, p.HamiltonCycle ∧ Uses G p ∧ Keeps F p

def PathOrder (F : Finset (Sym2 V)) :=
  ∃ a b, ∃ p : OrderWalk a b, p.Simple ∧ (∀ v, v ∈ p.vertices) ∧ Keeps F p

variable {G H : SimpleGraph V} {F : Finset (Sym2 V)}

theorem pairs_ok : Chain.Compatible (pairStep (V := V)) id := fun _ _ _ h => h

theorem Uses.copy_step (p : OrderWalk x y) (h : Uses G p) [Nonempty V] :
    ∃ q : (UGraph.asGraph G).Walk x y, q.vertices = p.vertices ∧
      q.edges.map Subtype.val = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e a p ih =>
    obtain ⟨q,eq,es⟩ := ih fun f m => h f (List.mem_cons_of_mem _ m)
    exact ⟨.cons ⟨e,h _ List.mem_cons_self⟩ a q,congrArg (List.cons _) eq,
      congrArg (List.cons e) es⟩

theorem Through.hamiltonian [Nonempty V] (h : Through G F) : HasCycle G := by
  obtain ⟨a,p,hp,valid,_⟩ := h
  obtain ⟨q,eq,es⟩ := valid.copy_step p
  have len := p.copy_length q eq
  refine ⟨a,q,⟨len.symm ▸ hp.1.1,eq.symm ▸ hp.1.2.1,?_⟩,fun v => eq.symm ▸ hp.2 v⟩
  exact List.Nodup.of_map Subtype.val (es.symm ▸ hp.1.2.2)

theorem Uses.simple_top (p : OrderWalk x y) (nd : p.Simple) : Uses ⊤ p := by
  intro e m
  obtain ⟨a,b,s,l,r,rfl⟩ := p.split_step m
  rw [Chain.Simple,Chain.splice_vertices] at nd
  rw [show e = s(a,b) from s,mem_edgeSet,top_adj]
  exact fun eq => nd.disjoint l.end_mem (eq.symm ▸ r.start_mem)

variable [Fintype V]

theorem Through.close (n : 3 ≤ Fintype.card V) (p : OrderWalk x y) (nd : p.Simple)
    (all : ∀ v, v ∈ p.vertices) (valid : Uses G p) (keep : Keeps F p) (adj : G.Adj y x) :
    Through G F := by
  have len := p.span_length nd all
  refine ⟨y,.cons s(y,x) rfl p,⟨Chain.cycle_cons pairs_ok rfl p nd (by omega),
    fun v => List.mem_cons_of_mem y (all v)⟩,?_,fun e m => List.mem_cons_of_mem _ (keep e m)⟩
  intro e m
  rcases List.mem_cons.mp m with rfl|m
  · exact G.mem_edgeSet.mpr adj
  exact valid e m

theorem PathOrder.top (n : 3 ≤ Fintype.card V) (h : PathOrder F) : Through ⊤ F := by
  obtain ⟨x,y,p,nd,all,keep⟩ := h
  have len := p.span_length nd all
  exact Through.close n p nd all (Uses.simple_top p nd) keep
    (p.simple_endpoints nd (by omega)).symm

theorem rotate_free (n : 3 ≤ Fintype.card V) (p : OrderWalk x y) (nd : p.Simple)
    (all : ∀ v, v ∈ p.vertices) (valid : Uses G p) (keep : Keeps F p)
    (sum : Fintype.card V + #F ≤ G.degree x + G.degree y) : Through G F := by
  let A := p.predecessors (G.Adj x)
  let B := G.neighborFinset y
  have a : #A = G.degree x := by
    have full : p.vertices.toFinset = univ := eq_univ_of_forall fun v =>
      List.mem_toFinset.mpr (all _)
    have h := p.predecessors_count (G.Adj x) nd
    rwa [if_neg (G.loopless.irrefl x),Nat.add_zero,full,← neighborFinset_eq_filter,
      card_neighborFinset_eq_degree] at h
  have b : #B = G.degree y := G.card_neighborFinset_eq_degree y
  have sub : A ∪ B ⊆ univ.erase y := by
    intro u m
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp m with h|h
    · exact p.last_not_predecessor _ nd h
    exact (G.mem_neighborFinset _ _).mp h |>.ne rfl
  have count := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ] at count
  have eq := card_union_add_card_inter A B
  have hit : ¬ A ∩ B ⊆ F.image p.origin := by
    intro cover
    have bound := (card_le_card cover).trans card_image_le
    omega
  obtain ⟨u,m,hole⟩ := not_subset.mp hit
  obtain ⟨ha,hb⟩ := mem_inter.mp m
  have uy := ((G.mem_neighborFinset _ _).mp hb).symm
  obtain ⟨v,e,s,xv,l,r,split⟩ := p.split_pred (G.Adj x) ha
  have free : e ∉ F := by
    intro me
    apply hole
    apply mem_image.mpr
    refine ⟨e,me,?_⟩
    have tr := (p.simple_path pairs_ok nd).1
    rw [split] at tr ⊢
    exact Chain.origin_at l r s tr
  let q : OrderWalk x v :=
    l.append (.cons s(u,y) rfl (r.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))))
  have perm : q.vertices.Perm p.vertices := by
    unfold q
    rw [Chain.splice_vertices,Chain.reverse_vertices,split,Chain.splice_vertices]
    exact List.Perm.append (.refl _) (List.reverse_perm _)
  apply Through.close n q (perm.nodup_iff.mpr nd) (fun v => perm.mem_iff.mpr (all v)) _ _ xv.symm
  · intro d md
    unfold q at md
    rw [Chain.append_edges,Chain.edges,List.mem_append,List.mem_cons,Chain.reverse_edges,
      List.mem_reverse] at md
    rcases md with h|rfl|h
    · apply valid;rw [split,Chain.append_edges];exact List.mem_append_left _ h
    · exact G.mem_edgeSet.mpr uy
    apply valid
    rw [split,Chain.append_edges,Chain.edges]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  intro d md
  have t := keep d md
  rw [split,Chain.append_edges,Chain.edges,List.mem_append,List.mem_cons] at t
  unfold q
  rw [Chain.append_edges,Chain.edges,List.mem_append,List.mem_cons,Chain.reverse_edges,
    List.mem_reverse]
  rcases t with h|rfl|h
  · exact .inl h
  · exact (free md).elim
  exact .inr (.inr h)

theorem remove_optional (n : 3 ≤ Fintype.card V) (miss : ¬G.Adj x y)
    (edges : ∀ d ∈ F, d ∈ G.edgeSet) (high : Fintype.card V + #F ≤ G.degree x + G.degree y)
    (h : Through (G ⊔ edge x y) F) : Through G F := by
  obtain ⟨u,p,hp,valid,keep⟩ := h
  have old (d : Sym2 V) (m : d ∈ p.edges) (ne : d ≠ s(x,y)) : d ∈ G.edgeSet := by
    have v := valid d m
    rw [edgeSet_sup,Set.mem_union] at v
    rcases v with t|t
    · exact t
    exfalso
    apply ne
    induction d using Sym2.inductionOn with
    | _ a b =>
      have e := (edge_adj ..).mp ((edge x y).mem_edgeSet.mp t)
      exact Sym2.eq_iff.mpr e.1
  by_cases use : s(x,y) ∈ p.edges
  · obtain ⟨a,b,eq,q,nd,all,perm⟩ := Chain.open_cycle hp use
    have no := (List.nodup_cons.mp (perm.nodup_iff.mpr hp.1.2.2)).1
    have sum : Fintype.card V + #F ≤ G.degree a + G.degree b := by
      rcases Sym2.eq_iff.mp (show s(x,y) = s(b,a) from eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rwa [add_comm (G.degree _)]
      exact high
    apply rotate_free n q nd all _ _ sum
    · intro d md
      exact old d (perm.mem_iff.mp (List.mem_cons_of_mem _ md)) (fun e => no (e ▸ md))
    intro d md
    rcases List.mem_cons.mp (perm.mem_iff.mpr (keep d md)) with rfl|m
    · exact (miss (G.mem_edgeSet.mp (edges _ md))).elim
    exact m
  exact ⟨u,p,hp,fun d m => old d m (fun e => use (e ▸ m)),keep⟩

theorem prescribed_edges (n : 3 ≤ Fintype.card V) (paths : PathOrder F)
    (edges : ∀ d ∈ F, d ∈ G.edgeSet)
    (high : ∀ x y, x ≠ y → ¬G.Adj x y → Fintype.card V + #F ≤ G.degree x + G.degree y) :
    Through G F := by
  by_contra no
  let S := {H : SimpleGraph V | G ≤ H ∧ ¬Through H F}
  obtain ⟨H,⟨le,bad⟩,max⟩ := S.toFinite.exists_maximal ⟨G,le_rfl,no⟩
  have top : H = ⊤ := by
    apply top_unique
    intro x y xy
    by_contra miss
    have next : Through (H ⊔ edge x y) F := by
      by_contra fail
      have sub : H ⊔ edge x y ≤ H := max ⟨le.trans le_sup_left,fail⟩ le_sup_left
      exact miss (sub ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,xy.ne⟩))))
    have sum := (high x y xy.ne (fun h => miss (le h))).trans
      (add_le_add (degree_le_of_le le) (degree_le_of_le le))
    exact bad (remove_optional n miss (fun d m => edgeSet_mono le (edges d m)) sum next)
  exact bad (top.symm ▸ paths.top n)

end Hamilton
end Xu
