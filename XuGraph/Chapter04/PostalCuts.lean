import XuGraph.Chapter04.PostalNetwork

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] (D : DGraph V E)
  {f : E ⊕ V ⊕ V → ℝ}

theorem postal_ends :
    D.postalNet.capacity D.startPost = ↑D.postalDemand ∧
    D.postalNet.capacity D.endPost = ↑D.postalDemand := by
  constructor
  · rw [CapacityNetwork.capacity,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [postalNet,startPost,postalGraph,Leaves,tail,head,postalDemand]
  rw [D.demand_total,CapacityNetwork.capacity,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [postalNet,endPost,postalGraph,Leaves,tail,head]

theorem postal_other (h : D.Strong) (C : D.postalNet.Cut) :
    C = D.startPost ∨ C = D.endPost ∨
      ∃ e : E, D.postalNet.graph.Leaves C.side (.inl e) := by
  have l : (Sum.inr false : V ⊕ Bool) ∈ C.side := C.start
  have r : (Sum.inr true : V ⊕ Bool) ∉ C.side := C.stop
  have same {B : D.postalNet.Cut} (e : C.side = B.side) : C = B := by
    cases C;cases B;congr
  by_cases a : ∃ x, Sum.inl x ∈ C.side
  · right
    by_cases b : ∃ y, Sum.inl y ∉ C.side
    · obtain ⟨x,m⟩ := a
      obtain ⟨y,n⟩ := b
      exact .inr ((D.reach_iff_cut x y).mp (h x y) (Sum.inl ⁻¹' C.side) m n)
    push Not at b
    left
    apply same
    ext z
    rcases z with v|_|_ <;> simp [endPost,b,l,r]
  push Not at a
  left
  apply same
  ext z
  rcases z with v|_|_ <;> simp [startPost,a,l,r]

theorem post_cut_bound (h : D.Strong) (C : D.postalNet.Cut) :
    D.postalNet.capacity C = D.postalDemand ∨
      ↑(D.postalDemand + 1) ≤ D.postalNet.capacity C := by
  rcases D.postal_other h C with rfl|rfl|⟨e,t⟩
  · exact .inl D.postal_ends.1
  · exact .inl D.postal_ends.2
  right
  unfold CapacityNetwork.capacity
  apply le_trans _ (single_le_sum (f := fun i => if D.postalNet.graph.Leaves C.side i then
    D.postalNet.weight i else (0 : ℝ)) (fun i _ => by dsimp only;split;exact D.postalNet.nonneg _;exact le_rfl)
    (mem_univ (.inl e)))
  simp only [if_pos t]
  exact le_rfl

theorem post_min_cuts (h : D.Strong) :
    D.postalNet.Minimum D.startPost ∧ D.postalNet.Minimum D.endPost := by
  have k (C : D.postalNet.Cut) : (D.postalDemand : ℝ) ≤ D.postalNet.capacity C := by
    rcases D.post_cut_bound h C with eq|le
    · exact eq.ge
    exact le_trans (Nat.cast_le.mpr (Nat.le_succ _)) le
  exact ⟨fun C => D.postal_ends.1.trans_le (k C),fun C => D.postal_ends.2.trans_le (k C)⟩

theorem postal_max (h : D.Strong) (m : D.postalNet.Maximum f) :
    D.postalNet.value f = D.postalDemand ∧
      (∀ v, f (.inr (.inl v)) = D.shortage v) ∧ (∀ v, f (.inr (.inr v)) = D.surplus v) := by
  obtain ⟨a,b⟩ := D.post_min_cuts h
  have u := (D.postalNet.tight_iff_optimal m.1 _).mpr ⟨m,a⟩
  have v := (D.postalNet.tight_iff_optimal m.1 _).mpr ⟨m,b⟩
  exact ⟨((D.postalNet.equal_iff_optimal m.1 _).mpr ⟨m,a⟩).trans D.postal_ends.1,
    fun x => u.1 (.inr (.inl x)) ⟨rfl,by simp [startPost,postalNet,postalGraph,head]⟩,
    fun y => v.1 (.inr (.inr y)) ⟨by simp [endPost,postalNet,postalGraph,tail],fun s => s rfl⟩⟩

theorem post_divergence (h : D.Strong) (m : D.postalNet.Maximum f) (v : V) :
    D.divergence (f ∘ Sum.inl) v = (D.shortage v : ℝ) - D.surplus v := by
  have eq := m.1.2 (.inl v) (by simp [postalNet]) (by simp [postalNet])
  rw [D.postal_conservation,(D.postal_max h m).2.1,(D.postal_max h m).2.2] at eq
  linarith

end Xu.DGraph
