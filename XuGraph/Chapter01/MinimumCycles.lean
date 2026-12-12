import XuGraph.Chapter01.Converse
import XuGraph.Chapter01.OddWalk

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V} {k : ℕ}

namespace Chain

theorem initial (p : Chain R x y) (hz : z ∈ p.vertices) :
    ∃ q : Chain R x z, q.vertices.Sublist p.vertices ∧
      z ∈ p.vertices.take (q.length + 1) := by
  induction p with
  | nil =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨.nil _,.refl _,List.mem_cons_self⟩
  | @cons a b _ e h q ih =>
    rcases List.mem_cons.mp hz with rfl | m
    · exact ⟨.nil _,(List.nil_sublist _).cons₂ _,List.mem_cons_self⟩
    obtain ⟨r,sub,mem⟩ := ih m
    exact ⟨.cons e h r,sub.cons₂ _,List.mem_cons_of_mem a mem⟩

theorem far_incoming [Fintype V] (ne : Nonempty V) (pos : 0 < k)
    (many : ∀ v, k+1 ≤ ({v} ∪ {w | ∃ e, R e w v} : Set V).ncard) :
    ∃ x y, ∃ p : Chain R x y, ∃ e, R e y x ∧ p.Simple ∧ k ≤ p.length := by
  classical
  obtain ⟨x,y,p,hm⟩ := maximum ne R
  by_contra! no
  let S := (p.vertices.take k).toFinset
  have sub : {x} ∪ {w | ∃ e, R e w x} ⊆ (S : Set V) := by
    intro z hz
    apply List.mem_toFinset.mpr
    rcases hz with h | ⟨e,a⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      cases k with
      | zero => contradiction
      | succ k => cases p <;> exact List.mem_cons_self
    obtain ⟨q,sub,m⟩ := p.initial (p.prev_mem hm a)
    have le := no x z q e a (sub.nodup hm.1)
    exact (List.take_sublist_take_left le).subset m
  have b := (many x).trans (Set.ncard_le_ncard sub)
  rw [Set.ncard_coe_finset] at b
  have lim := b.trans ((List.toFinset_card_le _).trans (List.length_take_le _ _))
  omega

end Chain

namespace UGraph
variable (G : UGraph V E)

theorem short_cycle (h : ¬ G.Simple) : ∃ n, Chain.CycleLength G.step n ∧ n ≤ 2 := by
  classical
  by_cases loops : ∀ a, ¬ G.Loop a
  · have dup : ¬ Function.Injective G.ends := fun f => h ⟨loops,f⟩
    unfold Function.Injective at dup
    push Not at dup
    obtain ⟨a,b,eq,ne⟩ := dup
    obtain ⟨⟨x,y⟩,e⟩ := Sym2.mk_surjective (G.ends a)
    have ax : G.ends a = s(x,y) := e.symm
    have by' : G.ends b = s(y,x) := eq.symm.trans (ax.trans Sym2.eq_swap)
    have xy : x ≠ y := by
      have z := loops a
      unfold Loop at z
      rw [ax] at z
      exact z
    let p : G.Walk x x := .cons a ax (.cons b by' (.nil _))
    refine ⟨2,⟨x,p,⟨by exact Nat.succ_pos _,?_,?_⟩,rfl⟩,le_rfl⟩
    · exact List.nodup_cons.mpr ⟨fun m => xy (List.mem_singleton.mp m).symm,List.nodup_singleton _⟩
    · exact List.nodup_cons.mpr ⟨fun m => ne (List.mem_singleton.mp m),List.nodup_singleton _⟩
  push Not at loops
  obtain ⟨a,loop⟩ := loops
  obtain ⟨⟨x,y⟩,e⟩ := Sym2.mk_surjective (G.ends a)
  unfold Loop at loop
  rw [← e] at loop
  obtain rfl : x = y := loop
  exact ⟨1,⟨x,.cons a e.symm (.nil _),⟨Nat.succ_pos _,List.nodup_singleton _,List.nodup_singleton _⟩,
    rfl⟩,by decide⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem dirac_cycle (s : G.Simple) (h : 2 ≤ G.minDegree) :
    ∃ n, Chain.CycleLength G.step n ∧ G.minDegree + 1 ≤ n := by
  classical
  have many (x : V) : G.minDegree + 1 ≤ ({x} ∪ {w | ∃ e, G.step e w x} : Set V).ncard := by
    let H := G.toSimpleGraph s
    have sub : (↑(insert x (H.neighborFinset x)) : Set V) ⊆ {x} ∪ {w | ∃ e, G.step e w x} := by
      intro w m
      rcases mem_insert.mp m with rfl | p
      · exact .inl rfl
      exact .inr (G.adj_symm ((H.mem_neighborFinset _ _).mp p))
    refine le_trans ?_ (Set.ncard_le_ncard sub)
    rw [Set.ncard_coe_finset,card_insert_of_notMem (by simp),
      SimpleGraph.card_neighborFinset_eq_degree,← G.simple_degree s]
    exact Nat.succ_le_succ (inf'_le _ (mem_univ _))
  obtain ⟨u,v,p,e,a,nd,le⟩ := Chain.far_incoming G.vertices (by omega) many
  exact ⟨p.length+1,⟨v,.cons e a p,Chain.cycle_cons (ends := G.ends)
    (fun _ _ _ eq => eq) a p nd (by omega),rfl⟩,Nat.succ_le_succ le⟩

theorem cycle_of_minDegree (h : 2 ≤ G.minDegree) : ∃ n, Chain.CycleLength G.step n := by
  by_cases s : G.Simple
  · obtain ⟨n,hn,_⟩ := G.dirac_cycle s h
    exact ⟨n,hn⟩
  obtain ⟨n,hn,_⟩ := G.short_cycle s
  exact ⟨n,hn⟩

end UGraph
namespace DGraph
variable (D : DGraph V E)

theorem directed_cycle {x : V} (p : D.DirectedWalk x x) (pos : 0 < p.length)
    (nd : p.vertices.tail.Nodup) : p.IsCycle := by
  refine ⟨pos,nd,?_⟩
  rw [D.head_sequence,List.tail_cons] at nd
  exact List.Nodup.of_map _ nd

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem cycle_of_minIn (s : D.Simple) (h : 0 < D.minIn) :
    ∃ n, Chain.CycleLength D.step n ∧ D.minIn + 1 ≤ n := by
  have many (x : V) : D.minIn+1 ≤ ({x} ∪ {w | ∃ e, D.step e w x} : Set V).ncard := by
    refine (D.in_neighbors_bound s _ (Set.singleton_nonempty x)).trans (Set.ncard_le_ncard ?_)
    rintro w (r|⟨e,⟨_,a⟩,rfl⟩)
    · exact .inl r
    exact .inr ⟨e,Prod.ext rfl a⟩
  obtain ⟨u,v,p,e,a,nd,le⟩ := Chain.far_incoming D.vertices h many
  exact ⟨p.length+1,⟨v,.cons e a p,D.directed_cycle _ (Nat.succ_pos _) nd,rfl⟩,Nat.succ_le_succ le⟩

theorem long_cycle (s : D.Simple) (h : 0 < max D.minOut D.minIn) :
    ∃ n, Chain.CycleLength D.step n ∧ max D.minOut D.minIn + 1 ≤ n := by
  rcases le_total D.minOut D.minIn with a|a
  · rw [max_eq_right a] at h ⊢
    exact D.cycle_of_minIn s h
  rw [max_eq_left a] at h ⊢
  obtain ⟨n,hn,le⟩ := D.reverse.cycle_of_minIn (D.reverse_simple s) h
  exact ⟨n,D.reverse_cycle.mp hn,le⟩

end DGraph
end Xu
