import XuGraph.Chapter01.Blocks
import XuGraph.Chapter01.LongPaths

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}

namespace Chain

def reverse (sym : ∀ ⦃e u v⦄, R e u v → R e v u) :
    {a b : V} → Chain R a b → Chain R b a
  | _, _, .nil a => .nil a
  | _, _, .cons e h p => (p.reverse sym).snoc e (sym h)

theorem reverse_vertices (p : Chain R x y) (sym : ∀ ⦃e u v⦄, R e u v → R e v u) :
    (p.reverse sym).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => rw [reverse,snoc_vertices,ih,vertices,List.reverse_cons]

theorem reverse_max (p : Chain R x y) (sym : ∀ ⦃e u v⦄, R e u v → R e v u)
    (hm : p.MaximalLength) : (p.reverse sym).MaximalLength := by
  refine ⟨?_,fun a b q hq => ?_⟩
  · rw [Simple,reverse_vertices,List.nodup_reverse]
    exact hm.1
  · have len := (p.reverse sym).length_vertices
    rw [reverse_vertices,List.length_reverse,length_vertices] at len
    exact (hm.2 q hq).trans (Nat.le_of_succ_le_succ len.le)

theorem simple_endpoints (p : Chain R x y) (nd : p.Simple) (pos : 0 < p.length) : x ≠ y := by
  cases p with
  | nil => exact False.elim ((lt_irrefl 0) pos)
  | cons _ _ p =>
    intro h
    exact (List.nodup_cons.mp nd).1 (h.symm ▸ p.end_mem)

end Chain
namespace UGraph
variable (G : UGraph V E)

theorem without_of_chain (p : G.Walk y z) (miss : x ∉ p.vertices) (hy : y ≠ x) (hz : z ≠ x) :
    (G.withoutVertex x).r ⟨y,hy⟩ ⟨z,hz⟩ := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c e step p ih =>
    have no : x ∉ p.vertices := fun hm => miss (List.mem_cons_of_mem _ hm)
    have hb : b ≠ x := fun h => no (h ▸ p.start_mem)
    exact Relation.ReflTransGen.head ⟨e,step⟩ (ih no hb hz)

theorem neighbor_without (h : G.Connected) (v : {u // u ≠ x}) :
    ∃ w : {u // u ≠ x}, G.Adj x w.val ∧ (G.withoutVertex x).r w v := by
  obtain ⟨z,hz⟩ := v
  obtain ⟨q⟩ := Chain.of_reach (R := fun e a b => G.ends e = s(a,b)) (h x z)
  obtain ⟨p,nd,_⟩ := q.erase_repetitions
  cases p with
  | nil => exact (hz rfl).elim
  | @cons a b c e step p =>
    have no := (List.nodup_cons.mp nd).1
    have hb : b ≠ x := fun h => no (h ▸ p.start_mem)
    exact ⟨⟨b,hb⟩,⟨e,step⟩,G.without_of_chain p no hb hz⟩

theorem same_after (p : G.Walk x y) (h : p.MaximalLength) (ne : x ≠ y) {w : {u // u ≠ x}}
    (a : G.Adj x w.val) : (G.withoutVertex x).r w ⟨y,ne.symm⟩ := by
  obtain ⟨e,r⟩ := G.adj_symm a
  have mem := p.prev_mem h r
  cases p with
  | nil => exact (ne rfl).elim
  | cons _ _ p =>
    have no := (List.nodup_cons.mp h.1).1
    obtain ⟨q,sub,_⟩ := p.suffix ((List.mem_cons.mp mem).resolve_left w.property)
    exact G.without_of_chain q (fun hv => no (sub.subset hv)) w.property ne.symm

theorem after_endpoint (h : G.Connected) (p : G.Walk x y) (hm : p.MaximalLength) (ne : x ≠ y) :
    ∀ u v, (G.withoutVertex x).r u v := by
  have joined (v : {u // u ≠ x}) : (G.withoutVertex x).r v ⟨y,ne.symm⟩ := by
    obtain ⟨w,adj,link⟩ := G.neighbor_without h v
    exact (G.withoutVertex x).trans ((G.withoutVertex x).symm link) (G.same_after p hm ne adj)
  exact fun u v => (G.withoutVertex x).trans (joined u) ((G.withoutVertex x).symm (joined v))

theorem two_endpoints [Fintype V] [Nontrivial V] (h : G.Connected) :
    ∃ x y : V, x ≠ y ∧ (∀ u v, (G.withoutVertex x).r u v) ∧
      (∀ u v, (G.withoutVertex y).r u v) := by
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices (fun e a b => G.ends e = s(a,b))
  obtain ⟨z,hz⟩ := exists_ne x
  obtain ⟨w,⟨e,a⟩,_⟩ := G.neighbor_without (x := x) h ⟨z,hz⟩
  have pos : 0 < p.length := by
    have nd : (Chain.cons (R := fun f a b => G.ends f = s(a,b)) e a (.nil w.val)).Simple :=
      List.nodup_cons.mpr ⟨by simpa [Chain.vertices] using Ne.symm w.property,
        List.nodup_singleton _⟩
    exact hm.2 _ nd
  have ne := p.simple_endpoints hm.1 pos
  have sym : ∀ ⦃e a b⦄, G.ends e = s(a,b) → G.ends e = s(b,a) :=
    fun _ _ _ r => r.trans (Sym2.eq_swap ..)
  exact ⟨x,y,ne,G.after_endpoint h p hm ne,
    G.after_endpoint h (p.reverse sym) (p.reverse_max sym hm) ne.symm⟩

theorem two_connected_vertices [Fintype V] [Nontrivial V] (h : G.Connected) :
    ∃ x y, x ≠ y ∧ G.ConnectedVertex x ∧ G.ConnectedVertex y := by
  obtain ⟨x,y,ne,l,r⟩ := G.two_endpoints h
  exact ⟨x,y,ne,(G.connected_after_iff h x ⟨y,ne.symm⟩).mpr l,
    (G.connected_after_iff h y ⟨x,ne⟩).mpr r⟩

theorem lift_without {u v : {z // z ≠ x}} (h : (G.withoutVertex x).r u v) :
    G.related.r u.val v.val := by
  change Relation.ReflTransGen (fun a b : {z // z ≠ x} => G.Adj a.val b.val) u v at h
  induction h with
  | refl => exact .refl
  | tail _ a ih => exact Relation.ReflTransGen.tail ih a

theorem connected_iff_deletions [Fintype V] (hn : 2 < G.order) :
    G.Connected ↔ ∃ x y : V, x ≠ y ∧ (∀ u v, (G.withoutVertex x).r u v) ∧
      (∀ u v, (G.withoutVertex y).r u v) := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide : 1 < 2) hn)
  refine ⟨G.two_endpoints,?_⟩
  rintro ⟨x,y,ne,l,r⟩ a b
  have some : ∃ z : V, z ≠ x ∧ z ≠ y := by
    by_contra! no
    have sub : (Finset.univ : Finset V) ⊆ {x,y} := by
      intro z _
      by_cases eq : z = x
      · simp [eq]
      · simp [no z eq]
    have le := Finset.card_le_card sub
    rw [Finset.card_univ,Finset.card_pair ne] at le
    exact (not_lt_of_ge le) hn
  obtain ⟨z,zx,zy⟩ := some
  have connected (t : V) : G.related.r t z := by
    by_cases eq : t = x
    · subst t; exact G.lift_without (r ⟨_,ne⟩ ⟨_,zy⟩)
    · exact G.lift_without (l ⟨_,eq⟩ ⟨_,zx⟩)
  exact G.related.trans (connected a) (G.related.symm (connected b))

end UGraph
end Xu
