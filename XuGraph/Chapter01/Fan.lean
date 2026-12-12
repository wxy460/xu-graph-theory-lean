import XuGraph.Chapter01.HamiltonLongPath
import XuGraph.Chapter01.Kings
import XuGraph.Chapter01.ShortestOdd

namespace Xu
variable {V E : Type*} {x y u v a b z : V} {R : E → V → V → Prop}

theorem Chain.append_vertices_full (p : Chain R x y) (q : Chain R y z) :
    (p.append q).vertices = p.vertices ++ q.vertices.tail := by
  induction p with
  | nil => cases q <;> rfl
  | cons e s p ih => exact congrArg (List.cons _) (ih q)

theorem Chain.snoc_append (p : Chain R x y) (q : Chain R z v) (e : E) (h : R e y z) :
    (p.snoc e h).append q = p.append (.cons e h q) := by
  rw [snoc,append_assoc];rfl

namespace UGraph
variable (G : UGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

def FanCondition :=
  ∀ x y, G.distance x y = 2 → G.order ≤ 2 * max (G.degree x) (G.degree y)

def LowEnds (x : V) :=
  ∀ y, ∀ p : G.Walk x y, p.MaximalLength → 2 * G.degree y < G.order

theorem low_close (fan : G.FanCondition) (low : G.LowEnds x) (p : G.Walk x y)
    (q : G.Walk x z) (hp : p.MaximalLength) (hq : q.MaximalLength)
    (l : G.Adj y u) (r : G.Adj u z) : z = y ∨ G.Adj z y := by
  by_contra neg
  have dist : G.distance z y = 2 := by
    refine le_antisymm (Chain.distance_two.mpr
      (.inr (.inr ⟨u,G.adj_symm r,G.adj_symm l⟩))) ?_
    rw [show (2 : ℕ∞) = 1+1 by norm_num]
    apply (ENat.add_one_le_iff (m := 1) (by decide)).mpr
    exact lt_of_not_ge fun le => neg (Chain.distance_one.mp le)
  have high := fan z y dist
  have d := low y p hp
  have e := low z q hq
  omega

theorem rotate_tail (fan : G.FanCondition) (low : G.LowEnds x)
    (l : G.Walk x a) (r : G.Walk a y) (hm : (l.append r).MaximalLength)
    (start : G.Adj a y) (m : v ∈ r.vertices.tail) :
    ∃ q : G.Walk a v, (l.append q).MaximalLength ∧ q.vertices.Perm r.vertices := by
  induction r with
  | nil => cases m
  | @cons a b y e step r ih =>
    obtain ⟨d,ad⟩ := start
    let rev := r.reverse (fun _ _ _ h => h.trans (Sym2.eq_swap ..))
    let q : G.Walk a b := .cons d ad rev
    have perm : q.vertices.Perm (Chain.cons e step r).vertices := by
      unfold q rev
      rw [Chain.vertices,Chain.reverse_vertices,Chain.vertices]
      exact List.Perm.cons _ (List.reverse_perm _)
    have mq : (l.append q).MaximalLength := by
      apply hm.perm
      unfold q rev
      rw [Chain.splice_vertices,Chain.splice_vertices,Chain.reverse_vertices]
      exact List.Perm.append (.refl _) (List.reverse_perm _)
    by_cases eq : v = b
    · subst v;exact ⟨q,mq,perm⟩
    have close := G.low_close fan low _ _ hm mq (G.adj_symm ⟨d,ad⟩) ⟨e,step⟩
    have mv : v ∈ r.vertices := m
    rw [r.first_tail,List.mem_cons] at mv
    have tail := mv.resolve_left eq
    have mr : ((l.snoc e step).append r).MaximalLength := by rwa [Chain.snoc_append]
    have adj : G.Adj b y := by
      rcases close with h|h
      · have nd := hm.1
        rw [Chain.Simple,Chain.splice_vertices] at nd
        have nd' := nd.of_append_right
        rw [r.first_tail,List.nodup_cons] at nd'
        have endIn : y ∈ r.vertices.tail := by
          cases r with
          | nil => cases tail
          | cons _ _ t => exact t.end_mem
        exact (nd'.1 (h.symm ▸ endIn)).elim
      exact h
    obtain ⟨t,mt,pt⟩ := ih (l.snoc e step) mr adj tail
    refine ⟨.cons e step t,?_,List.Perm.cons a pt⟩
    rwa [← Chain.snoc_append]

def PrefixLength (x : V) (k : ℕ) :=
  ∃ a y, ∃ l : G.Walk x a, ∃ r : G.Walk a y,
    l.length = k ∧ (l.append r).MaximalLength ∧ G.Adj a y

omit [Fintype E] [DecidableEq V] in
theorem prefix_exists (c : G.Connected) (n : 3 ≤ G.order)
    (p : G.Walk x y) (hm : p.MaximalLength) : ∃ k, G.PrefixLength x k := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide) n)
  obtain ⟨z,nz⟩ := exists_ne y
  obtain ⟨a,⟨e,h⟩,_⟩ := G.neighbor_without (x := y) c ⟨z,nz⟩
  obtain ⟨l,r,rfl⟩ := p.split_vertex (p.next_mem hm (e := e) h)
  exact ⟨_,_,_,l,r,rfl,hm,G.adj_symm ⟨e,h⟩⟩

theorem tail_closed (fan : G.FanCondition) (low : G.LowEnds x) (l : G.Walk x a)
    (r : G.Walk a y) (hm : (l.append r).MaximalLength) (start : G.Adj a y)
    (min : ∀ k, G.PrefixLength x k → l.length ≤ k)
    (mv : v ∈ r.vertices.tail) (edge : G.Adj v u) (ne : u ≠ a) : u ∈ r.vertices.tail := by
  obtain ⟨q,mq,perm⟩ := G.rotate_tail fan low l r hm start mv
  obtain ⟨e,s⟩ := edge
  have m := (l.append q).next_mem mq (e := e) s
  rw [Chain.mem_append] at m
  rcases m with left|right
  · obtain ⟨p,t,eq⟩ := l.split_vertex left
    have pos : t.length ≠ 0 := fun h => ne (t.zero_endpoints h)
    have le := min p.length ⟨u,v,p,t.append q,rfl,by rwa [← Chain.append_assoc,← eq],G.adj_symm ⟨e,s⟩⟩
    rw [eq,Chain.append_length] at le
    omega
  have mr := perm.mem_iff.mp right
  rw [r.first_tail,List.mem_cons] at mr
  exact mr.resolve_left ne

theorem high_end (s : G.Simple) (block : G.Block) (n : 3 ≤ G.order)
    (fan : G.FanCondition) (no : G.NonHamiltonian)
    (p : G.Walk x y) (hm : p.MaximalLength) :
    ∃ z, ∃ q : G.Walk x z, q.MaximalLength ∧ G.order ≤ 2 * G.degree z := by
  classical
  by_contra! low
  have h := G.prefix_exists block.1 n p hm
  obtain ⟨a,b,l,r,len,max,adj⟩ := Nat.find_spec h
  have min (k) (m : G.PrefixLength x k) : l.length ≤ k := len.trans_le (Nat.find_min' h m)
  have xa : x ≠ a := by
    intro eq
    apply (G.longest_end_bound s block.1 n no _ max).2.1
    exact eq.symm ▸ adj
  have ba : b ≠ a := (show (G.toSimpleGraph s).Adj a b from adj).ne.symm
  have mb := r.end_mem
  rw [r.first_tail,List.mem_cons] at mb
  have reaches := (G.connected_after_iff block.1 a ⟨x,xa⟩).mp (block.2 a) ⟨b,ba⟩ ⟨x,xa⟩
  have all (u : {v // v ≠ a}) (reach : (G.withoutVertex a).r ⟨b,ba⟩ u) : u.val ∈ r.vertices.tail := by
    induction reach with
    | refl => exact mb.resolve_left ba
    | @tail d u _ m ih => exact G.tail_closed fan low l r max adj min ih m u.property
  have nd := max.1
  rw [Chain.Simple,Chain.append_vertices_full] at nd
  exact nd.disjoint l.start_mem (all _ reaches)

theorem fan (s : G.Simple) (block : G.Block) (n : 3 ≤ G.order) (h : G.FanCondition) :
    G.Hamiltonian := by
  by_contra no
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices G.step
  obtain ⟨z,q,mq,hz⟩ := G.high_end s block n h no p hm
  have sym : ∀ ⦃e a b⦄, G.step e a b → G.step e b a := fun _ _ _ r => r.trans (Sym2.eq_swap ..)
  obtain ⟨w,t,mt,hw⟩ := G.high_end s block n h no (q.reverse sym) (q.reverse_max sym mq)
  have le := (G.longest_end_bound s block.1 n no t mt).2.2
  have size := List.Nodup.length_le_card mt.1
  rw [t.length_vertices] at size
  unfold order at hz hw
  omega

def threeIsolated : UGraph (Fin 3) Empty := ⟨inferInstance,Empty.elim⟩

theorem fan_counter : threeIsolated.Simple ∧ threeIsolated.order = 3 ∧
    (∀ x, threeIsolated.ConnectedVertex x) ∧ threeIsolated.FanCondition ∧
    threeIsolated.NonHamiltonian := by
  have inj : Function.Injective (Quotient.mk threeIsolated.related) := by
    intro x y eq
    have r := Quotient.exact eq
    induction r with
    | refl => rfl
    | tail _ a => obtain ⟨e,_⟩ := a;exact e.elim
  refine ⟨⟨fun e => e.elim,fun {e} => e.elim⟩,by decide,?_,?_,?_⟩
  · intro x
    have a : Nat.card (Fin 3) ≤ threeIsolated.components :=
      Nat.card_le_card_of_injective _ inj
    have b : threeIsolated.componentsAfter x ≤ Nat.card {v // v ≠ x} :=
      Nat.card_le_card_of_surjective (Quotient.mk (threeIsolated.withoutVertex x)) Quotient.mk_surjective
    exact not_lt.mpr (b.trans ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans a))
  · intro x y h
    rcases Chain.distance_two.mp h.le with rfl|⟨e,_⟩|⟨z,⟨e,_⟩,_⟩
    · change Chain.distance threeIsolated.step x x = 2 at h
      rw [Chain.distance_self] at h
      norm_num at h
    · exact e.elim
    exact e.elim
  rintro ⟨x,p,hp⟩
  cases p with
  | nil => exact Nat.lt_irrefl 0 hp.1.1
  | cons e => exact e.elim

end UGraph
end Xu
