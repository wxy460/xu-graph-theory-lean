import XuGraph.Chapter01.PrimitiveWalks
import XuGraph.Chapter01.FrobeniusSet

namespace Xu.DGraph
open Finset Frobenius

variable {V E : Type*} [Fintype V] (D : DGraph V E) {x y : V} {i j k : ℕ}

noncomputable def cycleLengths : Finset ℕ := by
  classical
  exact (range (D.order+1)).filter (Chain.CycleLength D.step)

noncomputable def period := Nat.setGcd D.cycleLengths

theorem cycle_mem : k ∈ D.cycleLengths ↔ Chain.CycleLength D.step k := by
  classical
  unfold cycleLengths
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.bound.2),h⟩⟩

theorem cycle_divides (h : Chain.CycleLength D.step k) : D.period ∣ k :=
  Nat.setGcd_dvd_of_mem (D.cycle_mem.mpr h : k ∈ (D.cycleLengths : Set ℕ))

theorem closed_in_sums (h : D.WalkAt x x k) : k ∈ sums D.cycleLengths := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨L,all,perm⟩ := p.decompose
  rw [Chain.length,perm.length_eq]
  clear perm
  induction L with
  | nil => exact (sums _).zero_mem
  | cons c L ih =>
    rw [List.flatMap_cons,List.length_append]
    apply (sums _).add_mem _ (ih (fun a m => all _ (List.mem_cons_of_mem _ m)))
    have r := all c List.mem_cons_self
    have nd := r.2
    change c.walk.vertices.tail.Nodup at nd
    rw [D.head_sequence,List.tail_cons] at nd
    have cyc : c.walk.IsCycle := ⟨r.1,r.2,List.Nodup.of_map D.head nd⟩
    apply AddSubmonoid.subset_closure
    exact D.cycle_mem.mpr ⟨c.base,c.walk,cyc,rfl⟩

theorem closed_dvd (h : D.WalkAt x x k) : D.period ∣ k :=
  Nat.setGcd_dvd_of_mem_closure (D.closed_in_sums h)

theorem primitive_period (h : D.Primitive) : D.period = 1 := by
  obtain ⟨a⟩ := D.vertices
  obtain ⟨k,pos,all⟩ := h
  have next := D.all_later pos all (Nat.le_succ k)
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (D.closed_dvd (all a a))).mpr
    (D.closed_dvd (next a a)))

theorem detours (s : D.Strong) (a : V) (S : Finset ℕ) (sub : S ⊆ D.cycleLengths) :
    ∃ n, ∀ f : ℕ → ℕ, D.WalkAt a a (n + ∑ i ∈ S, f i * i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ => by simp only [sum_empty,zero_add];exact D.walk_zero a⟩
  | @insert i S out ih =>
    obtain ⟨x,p,hp,len⟩ := D.cycle_mem.mp (sub (mem_insert_self i S))
    obtain ⟨u,_,l⟩ := D.walk_short s a x
    obtain ⟨v,_,r⟩ := D.walk_short s x a
    obtain ⟨n,all⟩ := ih (fun _ m => sub (mem_insert_of_mem m))
    refine ⟨u+v+n,fun f => ?_⟩
    have loop : D.WalkAt x x i := ⟨p,len⟩
    have val := ((l.join (loop.iterate (f i))).join r).join (all f)
    rw [sum_insert out]
    convert val using 1
    omega

theorem extend_sums (s : D.Strong) (a : V) :
    ∃ n, ∀ m ∈ sums D.cycleLengths, D.WalkAt a a (n+m) := by
  obtain ⟨n,h⟩ := D.detours s a D.cycleLengths (Finset.Subset.refl _)
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨f,rfl⟩ := (represented _).mp hm
  exact h f

theorem primitive_of_period (s : D.Strong) (g : D.period = 1) : D.Primitive := by
  obtain ⟨a⟩ := D.vertices
  obtain ⟨n,p⟩ := D.extend_sums s a
  obtain ⟨t,pos,h⟩ := schur g
  refine ⟨n+t+2*D.order,by omega,fun x y => ?_⟩
  obtain ⟨i,u,l⟩ := D.walk_short s x a
  obtain ⟨j,v,r⟩ := D.walk_short s a y
  let m := t + 2*D.order - i - j
  have ge : t ≤ m := by unfold m;omega
  have val := (l.join (p _ (h m ge))).join r
  convert val using 1
  unfold m
  omega

theorem rosenblatt : D.Primitive ↔ D.Strong ∧ D.period = 1 :=
  ⟨fun h => ⟨D.primitive_strong h,D.primitive_period h⟩,fun h => D.primitive_of_period h.1 h.2⟩

theorem short_cycle (h : D.Primitive) (n : 2 ≤ D.order) :
    ∃ k, k < D.order ∧ Chain.CycleLength D.step k := by
  by_contra! bad
  have dv : D.order ∣ D.period := by
    apply Nat.dvd_setGcd_iff.mpr
    intro i m
    have cyc := D.cycle_mem.mp m
    have le : i ≤ D.order := cyc.bound.2
    have eq : i = D.order := le_antisymm le (le_of_not_gt fun lt => bad i lt cyc)
    rw [eq]
  rw [D.primitive_period h,Nat.dvd_one] at dv
  omega

end Xu.DGraph
