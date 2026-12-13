import XuGraph.Chapter04.FlippedArcs

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype E] {x y : V}

namespace DGraph
variable (D : DGraph V E)

def pathLoad (L : List (D.DirectedWalk x y)) (e : E) : ℝ :=
  if e ∈ L.flatMap Chain.edges then 1 else 0

variable [DecidableEq V]

theorem packing_flow (d : x ≠ y) (L : List (D.DirectedWalk x y))
    (n : (L.flatMap Chain.edges).Nodup) :
    D.UnitFlow x y L.length (D.pathLoad L) := by
  induction L with
  | nil =>
    refine ⟨fun _ => .inl rfl,?_,fun v _ _ => ?_⟩ <;> simp [divergence,pathLoad]
  | cons p L ih =>
    rw [List.flatMap_cons,List.nodup_append] at n
    have h := ih n.2.1
    have u (e) (m : e ∈ p.edges) : D.pathLoad (p::L) e = 1 :=
      if_pos (List.mem_append_left _ m)
    have w : D.removePath (D.pathLoad (p::L)) p = D.pathLoad L := by
      funext e
      by_cases m : e ∈ p.edges
      · have q : e ∉ L.flatMap Chain.edges := fun a => n.2.2 e m e a rfl
        simp [removePath,pathLoad,m,q]
      simp [removePath,pathLoad,m]
    have t (v) := D.divergence_remove p n.1 u v
    simp only [w] at t
    refine ⟨fun e => by unfold pathLoad; split <;> simp,?_,fun v i j => ?_⟩
    · have a := t x
      rw [h.start] at a
      simp [d.symm] at a
      rw [List.length_cons,Nat.cast_succ]
      exact (eq_sub_iff_add_eq.mp a).symm
    have a := t v
    rw [h.middle v i j] at a
    simpa [Ne.symm i,Ne.symm j] using a.symm

end DGraph

namespace CapacityNetwork
variable (N : CapacityNetwork V E) (c : E → ℕ)

def copies : DGraph V (Σ e, Fin (c e)) :=
  ⟨N.graph.vertices,fun i => N.graph.ends i.1⟩

def combine (g : (Σ e, Fin (c e)) → ℝ) (e : E) := ∑ i, g ⟨e,i⟩

theorem copies_cut (h : ∀ e, N.weight e = c e) (C : N.Cut) :
    N.capacity C = ((N.copies c).outSize C.side : ℝ) := by
  rw [capacity,DGraph.outSize,Fintype.sum_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  change (if N.graph.Leaves C.side e then N.weight e else 0) =
    ↑(∑ _ : Fin (c e), if N.graph.Leaves C.side e then 1 else (0 : ℕ))
  by_cases i : N.graph.Leaves C.side e <;> simp [i,h]

variable [DecidableEq V]

theorem copies_net (g : (Σ e, Fin (c e)) → ℝ) (v : V) :
    N.net (combine c g) v = (N.copies c).divergence g v := by
  rw [net,DGraph.divergence,Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  change _ = (∑ i : Fin (c e), if N.graph.tail e = v then g ⟨e,i⟩ else 0) -
    ∑ i : Fin (c e), if N.graph.head e = v then g ⟨e,i⟩ else 0
  by_cases i : N.graph.tail e = v <;> by_cases j : N.graph.head e = v <;>
    simp [combine,i,j]

theorem copies_flow (h : ∀ e, N.weight e = c e) {g : (Σ e, Fin (c e)) → ℝ} {k : ℕ}
    (a : (N.copies c).UnitFlow N.source N.sink k g) :
    N.IntegralFlow (combine c g) ∧ N.value (combine c g) = k := by
  have s (e) : ∃ n : ℕ, combine c g e = n ∧ n ≤ c e := by
    let S := univ.filter (fun i : Fin (c e) => g ⟨e,i⟩ = 1)
    refine ⟨S.card,?_,(card_le_univ _).trans (Fintype.card_fin _).le⟩
    dsimp [S,combine]
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rcases a.binary ⟨e,i⟩ with p|p <;> simp [p]
  refine ⟨⟨⟨fun e => ?_,fun v i j => ?_⟩,fun e => ?_⟩,?_⟩
  · obtain ⟨n,t,b⟩ := s e
    rw [t,h]
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr b⟩
  · rw [N.copies_net,a.middle v i j]
  · obtain ⟨n,t,_⟩ := s e
    exact ⟨n,t⟩
  rw [value,N.copies_net,a.start]

variable [Fintype V]

theorem from_packing (h : ∀ e, N.weight e = c e)
    (r : Chain.EdgePaths (N.copies c).step N.source N.sink
      ((N.copies c).localEdge N.source N.sink)) :
    ∃ f C, N.IntegralFlow f ∧ N.Maximum f ∧ N.Minimum C ∧ N.value f = N.capacity C := by
  obtain ⟨L,b,n,_⟩ := r
  obtain ⟨w,t⟩ := N.copies_flow c h ((N.copies c).packing_flow N.distinct L n)
  have a : {k | ∃ S, N.source ∈ S ∧ N.sink ∉ S ∧ (N.copies c).outSize S = k}.Nonempty :=
    ⟨_,{N.source},rfl,N.distinct.symm,rfl⟩
  obtain ⟨S,i,j,z⟩ := Nat.sInf_mem a
  let C : N.Cut := ⟨S,i,j⟩
  have u : N.value (combine c ((N.copies c).pathLoad L)) = N.capacity C := by
    rw [N.copies_cut c h,t,b]
    exact congrArg Nat.cast z.symm
  have m := N.optimal_of_equal _ w.1 C u
  exact ⟨_,C,w,m.1,m.2,u⟩

theorem integral_by_menger (i : N.Integral) :
    ∃ f C, N.IntegralFlow f ∧ N.Maximum f ∧ N.Minimum C ∧ N.value f = N.capacity C := by
  choose n t using i
  apply N.from_packing n t
  apply (N.copies n).direct_paths N.distinct
  intro S a b
  exact Nat.sInf_le (s := {k | ∃ T, N.source ∈ T ∧ N.sink ∉ T ∧ (N.copies n).outSize T = k})
    ⟨S,a,b,rfl⟩

end CapacityNetwork
end
end Xu
