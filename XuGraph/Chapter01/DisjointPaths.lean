import XuGraph.Chapter01.TrailDegrees

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {x y : V}

theorem paths_of_segments {ts : List (List E)}
    (all : ∀ es ∈ ts, Chain.Segment D.step (· = x) (· = y) es) :
    ∃ ps : List (D.DirectedWalk x y), ps.length = ts.length ∧
      (ps.flatMap Chain.edges).Sublist ts.flatten ∧ ∀ p ∈ ps, p.Path ∧ p.Simple := by
  induction ts with
  | nil => exact ⟨[],rfl,.refl _,by simp⟩
  | cons l ts ih =>
    obtain ⟨a,b,rfl,rfl,p,rfl⟩ := all l List.mem_cons_self
    obtain ⟨q,_,path,nd,_,sub⟩ := p.contains_path D.compatible
    obtain ⟨ps,len,s,ok⟩ := ih (fun e m => all e (List.mem_cons_of_mem _ m))
    refine ⟨q :: ps,congrArg Nat.succ len,sub.append s,?_⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨path,nd⟩
    exact ok _ m

theorem disjoint_paths_of_balance [Fintype V] [DecidableEq V] [Fintype E] {k : ℕ}
    (c : D.Connected) (hx : D.outDegree x = D.inDegree x+k) (hy : D.inDegree y = D.outDegree y+k)
    (bal : ∀ z, z ≠ x → z ≠ y → D.BalancedAt z) :
    ∃ ps : List (D.DirectedWalk x y), ps.length = k ∧
      (ps.flatMap Chain.edges).Nodup ∧ ∀ p ∈ ps, p.Path ∧ p.Simple := by
  by_cases zero : k = 0
  · exact ⟨[],zero.symm,.nil,by simp⟩
  have ne : x ≠ y := by rintro rfl;omega
  have value (z : V) : D.imbalance z = (if z = x then k else 0) + (if z = y then k else 0) := by
    unfold imbalance
    by_cases a : z = x
    · subst z;rw [if_pos rfl,if_neg ne];omega
    by_cases b : z = y
    · subst z;rw [if_pos rfl,if_neg a];omega
    rw [if_neg a,if_neg b,bal z a b]
    simp
  have total : ∑ v, D.imbalance v = 2*k := by
    simp_rw [value]
    rw [sum_add_distrib]
    simp [two_mul]
  obtain ⟨ts,len,nd,_,all⟩ := D.directed_trail_partition c (by omega) total
  have seg : ∀ es ∈ ts, Chain.Segment D.step (· = x) (· = y) es := by
    intro es m
    obtain ⟨_,a,b,ha,hb,q⟩ := all es m
    refine ⟨a,b,?_,?_,q⟩
    · by_contra e
      by_cases e' : a = y
      · subst a;omega
      exact ha.ne (bal a e e').symm
    by_contra e
    by_cases e' : b = x
    · subst b;omega
    exact hb.ne (bal b e' e)
  obtain ⟨ps,l,s,a⟩ := D.paths_of_segments seg
  exact ⟨ps,l.trans len,s.nodup nd,a⟩

end Xu.DGraph
