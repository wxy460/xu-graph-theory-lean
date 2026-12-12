import XuGraph.Chapter01.ShortestOdd
import XuGraph.Chapter01.Induced
import XuGraph.Chapter01.Mantel

namespace Xu.UGraph
open Finset SimpleGraph
variable {V E : Type*} (G : UGraph V E) {x : V} {k : ℕ}

theorem triangle_free (s : G.Simple) (no : ¬ Chain.CycleLength G.step 3) :
    (G.toSimpleGraph s).CliqueFree 3 := by
  rw [cliqueFree_iff]
  constructor
  intro f
  have e (i j : Fin 3) (ne : i ≠ j) : G.Adj (f i) (f j) := f.map_adj_iff.mpr ne
  obtain ⟨a,ha⟩ := e 0 1 (by decide)
  obtain ⟨b,hb⟩ := e 1 2 (by decide)
  obtain ⟨c,hc⟩ := e 2 0 (by decide)
  let p : G.Walk (f 0) (f 0) := .cons a ha (.cons b hb (.cons c hc (.nil _)))
  apply no
  refine ⟨_,p,p.reduced_cycle (ends := G.ends) (fun _ _ _ h => h) ?_ (Nat.succ_pos _)
    (by decide : 3 ≠ 2),rfl⟩
  change [f 1,f 2,f 0].Nodup
  simp [f.injective.eq_iff]

theorem no_length_one (s : G.Simple) (p : G.Walk x x) : p.length ≠ 1 := by
  intro eq
  cases p with
  | nil => contradiction
  | @cons a b _ e h q =>
    have z := q.zero_endpoints (Nat.succ.inj eq)
    subst b
    exact s.1 e (by rw [Loop,h];rfl)

variable [DecidableEq V]

theorem odd_set_bound (s : G.Simple) [DecidableRel (G.toSimpleGraph s).Adj]
    (p : G.Walk x x) (hp : p.ShortestOdd) (long : 5 ≤ p.length) :
    ∃ P : Finset V, #P = p.length ∧ ∀ v, ∑ u ∈ P, entry (G.toSimpleGraph s) v u ≤ 2 := by
  let P := p.vertices.tail.toFinset
  refine ⟨P,by rw [show P = _ from rfl,List.toFinset_card_of_nodup hp.1.1.2.1,List.length_tail,
    p.length_vertices,Nat.add_sub_cancel],?_⟩
  intro v
  unfold entry
  rw [← card_filter]
  by_contra! large
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp large
  have mem (z : V) (m : z ∈ P) := List.mem_of_mem_tail (List.mem_toFinset.mp m)
  exact G.shortest_odd_neighbors p hp long (mem _ (mem_filter.mp ha).1)
    (mem _ (mem_filter.mp hb).1) (mem _ (mem_filter.mp hc).1) ab ac bc
    (w := v) (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2

variable [Fintype V] [Fintype E]

theorem odd_minimum_bound (s : G.Simple) (p : G.Walk x x) (hp : p.ShortestOdd)
    (long : 5 ≤ p.length) : p.length * G.minDegree ≤ 2 * G.order := by
  classical
  let H := G.toSimpleGraph s
  obtain ⟨P,c,b⟩ := G.odd_set_bound s p hp long
  have lo : #P * G.minDegree ≤ ∑ u ∈ P, G.degree u :=
    card_nsmul_le_sum P _ _ (fun u _ => inf'_le G.degree (mem_univ u))
  have eq : ∑ u ∈ P, G.degree u = ∑ v, ∑ u ∈ P, entry H v u := by
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro u _
    rw [G.simple_degree s,← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
    exact sum_congr rfl fun v _ => by simp only [entry,H,H.adj_comm (u := u) (v := v)]
  rw [eq,c] at lo
  exact lo.trans (by simpa only [smul_eq_mul,card_univ,order,mul_comm] using
    sum_le_card_nsmul univ _ 2 (fun v _ => b v))

theorem short_odd_cycle (s : G.Simple) (h : ¬ G.Bipartite) (hk : 2 ≤ k)
    (big : 2 * G.order / (2*k+1) < G.minDegree) :
    ∃ n, Chain.CycleLength G.step n ∧ Odd n ∧ n ≤ 2*k-1 := by
  classical
  obtain ⟨v⟩ := G.vertices
  haveI : Nontrivial V := by
    have lo : G.minDegree ≤ G.degree v := inf'_le G.degree (mem_univ _)
    rw [G.simple_degree s] at lo
    have := lo.trans_lt ((G.toSimpleGraph s).degree_lt_card_verts v)
    exact Fintype.one_lt_card_iff_nontrivial.mp (lt_of_le_of_lt (Nat.zero_le _ |>.trans_lt big) this)
  obtain ⟨x,p,hp⟩ := G.shortest_odd h
  refine ⟨_,⟨_,p,hp.1.1,rfl⟩,hp.1.2,?_⟩
  have odd := Nat.odd_iff.mp hp.1.2
  by_contra! lt
  have le : 2*k+1 ≤ p.length := by omega
  have bound := G.odd_minimum_bound s p hp (by omega)
  exact (Nat.lt_mul_of_div_lt big (by omega)).not_ge
    ((Nat.mul_le_mul_left G.minDegree le).trans (by rwa [mul_comm]))

theorem nonbipartite_triangle (s : G.Simple) (h : ¬ G.Bipartite)
    (big : (G.order-1)^2 + 4 < 4 * G.size) : Chain.CycleLength G.step 3 := by
  classical
  let H := G.toSimpleGraph s
  haveI : Nontrivial V := by
    have pos : 0 < Fintype.card E := by change 0 < G.size; omega
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨⟨u,v⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
    exact ⟨u,v,fun m => s.1 e (by rw [Loop,← eq,m];rfl)⟩
  by_contra no
  obtain ⟨x,p,hp⟩ := G.shortest_odd h
  have long : 5 ≤ p.length := by
    have a := Nat.odd_iff.mp hp.1.2
    have b := G.no_length_one s p
    have c : p.length ≠ 3 := fun eq => no ⟨x,p,hp.1.1,eq⟩
    omega
  obtain ⟨P,c,b⟩ := G.odd_set_bound s p hp long
  let T := Pᶜ
  let count (A B : Finset V) := ∑ v ∈ A, ∑ u ∈ B, entry H v u
  have bound (A : Finset V) : count A P ≤ #A * 2 :=
    sum_le_card_nsmul A _ _ fun v _ => b v
  have outside : 2 * count T T ≤ #T ^ 2 := by
    let F := H.induce (T : Set V)
    have free : F.CliqueFree 3 :=
      CliqueFree.comap (Embedding.induce (T : Set V)) (G.triangle_free s no)
    have e := (mantel_equality F free).1
    rw [show Fintype.card ↥(T : Set V) = #T from Fintype.card_coe T] at e
    unfold count
    rw [← induced_count]
    exact (by rw [← mul_assoc];exact e)
  have flip : count P T = count T P := by
    unfold count
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
      simp only [entry,H.adj_comm (u := u) (v := v)]
  have total : 2 * G.size = count P P + count T P + (count P T + count T T) := by
    rw [← G.handshaking]
    unfold count T
    rw [sum_add_sum_compl,sum_add_sum_compl,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [sum_add_sum_compl,G.simple_degree s,← card_neighborFinset_eq_degree,
      neighborFinset_eq_filter,card_filter]
    rfl
  have ct : #T + #P = G.order := by
    unfold T order
    rw [card_compl,Nat.sub_add_cancel (card_le_univ _)]
  have a : 4 * G.size ≤ 4 * #P + 8 * #T + #T^2 := by
    have := bound P
    have := bound T
    omega
  have q : G.order-1 = #T + 4 + (#P-5) := by omega
  have z : #P = (#P-5) + 5 := by omega
  rw [q] at big
  rw [z] at a
  nlinarith

end Xu.UGraph
