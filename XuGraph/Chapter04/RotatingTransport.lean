import XuGraph.Chapter04.IrrationalTransport

namespace Xu.Endless
noncomputable section

structure Stage (f : E → ℝ) (d : ℝ) (a b c : E) : Prop where
  flow : N.Flow f
  bound : ∀ i, f i ≤ N.value f
  total : N.value f + (1 + ratio) * d = 2 + ratio
  high : N.residual f (a,false) = d
  low : N.residual f (b,false) = d * ratio
  zero : N.residual f (c,false) = 0

abbrev Fits (p : N.Route) (a b c : E) :=
  p.vertices.Nodup ∧ (a,false) ∈ p.edges ∧ (b,false) ∈ p.edges ∧ (c,true) ∈ p.edges ∧
    ∀ i ∈ p.edges, i = (a,false) ∨ i = (b,false) ∨ i = (c,true) ∨ (3 ≤ i.1 ∧ i.2 = false)

theorem schedules : Fits first 0 1 2 ∧ Fits second 2 0 1 ∧ Fits third 1 2 0 := by
  simp +decide

theorem at_seed : Stage (N.augment 0 seed) 1 0 1 2 := by
  obtain ⟨a,b⟩ := seed_step
  obtain ⟨h,k⟩ := N.augmented N.zero_flow a
  rw [b,value_zero,zero_add] at k
  refine ⟨h,fun i => ?_,by rw [k]; ring,?_,?_,?_⟩
  · have l := N.augment_le_add a i
    simpa [k,b] using l
  all_goals
    unfold CapacityNetwork.augment
    rw [b]
    simp +decide [CapacityNetwork.residual,CapacityNetwork.adjust,seed,Chain.edges,N,cap]

theorem min_cap (e : E) : ratio ≤ N.weight e := by
  change ratio ≤ cap e
  unfold cap
  split_ifs <;> linarith [small]

theorem auxiliary {i : E} (h : 3 ≤ i) : 6 ≤ N.weight i := by
  have n : i ≠ 1 := by intro t;rw [t] at h; exact (by decide : ¬(3 : E) ≤ 1) h
  change 6 ≤ cap i
  rw [cap,if_neg n,if_neg (not_lt_of_ge h)]
  split <;> norm_num

variable {f : E → ℝ} {d : ℝ} {a b c : E} {p : N.Route}

theorem Stage.gain (s : Stage f d a b c) (h : Fits p a b c) (u : 0 < d) (v : d ≤ 1) :
    N.Augmenting f p ∧ N.bottleneck f p = d * ratio := by
  have m : d * ratio ≤ ratio := mul_le_of_le_one_left pos.le v
  apply N.step_of_residuals h.1 (mul_pos u pos) _ ⟨_,h.2.2.1,s.low⟩
  intro i t
  rcases h.2.2.2.2 i t with rfl|rfl|rfl|⟨l,r⟩
  · rw [s.high]
    exact mul_le_of_le_one_right u.le small.le
  · exact s.low.ge
  · have j := s.zero
    change N.weight c - f c = 0 at j
    change d * ratio ≤ f c
    exact m.trans ((min_cap _).trans (sub_eq_zero.mp j).le)
  · rw [CapacityNetwork.residual,if_neg (by simp [r])]
    linarith [auxiliary l,s.bound i.1,s.total,small]

theorem Stage.rotate (s : Stage f d a b c) (h : Fits p a b c) (u : 0 < d) (v : d ≤ 1) :
    Stage (N.augment f p) (d * ratio) c a b := by
  obtain ⟨w,bn⟩ := s.gain h u v
  obtain ⟨k,l⟩ := N.augmented s.flow w
  have t := N.graph.signed_once (N.graph.signed_simple p w.1)
  obtain ⟨_,i,j,r,_⟩ := h
  refine ⟨k,fun e => ?_,?_,?_,?_,?_⟩
  · rw [l]
    exact (N.augment_le_add w e).trans (add_le_add_left (s.bound e) _)
  · rw [l,bn]
    linear_combination s.total + d * quadratic
  · rw [N.backward_update r (fun y => t c y r) bn,s.zero,zero_add]
  · rw [N.forward_update i (t a i) bn,s.high,mul_assoc,quadratic,mul_sub,mul_one]
  · rw [N.forward_update j (t b j) bn,s.low,sub_self]

end
end Xu.Endless
