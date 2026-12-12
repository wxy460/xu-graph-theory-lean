import XuGraph.Chapter01.Rosenblatt
import XuGraph.Chapter01.PrimitiveMatrices

namespace Xu

theorem saturation {V : Type*} [Fintype V] (R : V → V → Prop) (F : ℕ → Set V)
    (step : ∀ i y, y ∈ F (i+1) ↔ ∃ x ∈ F i, R x y)
    (inc : F 0 ⊆ F 1) (eventual : ∃ k, F k = Set.univ)
    {m : ℕ} (h₀ : m ≤ (F 0).ncard) : F (Fintype.card V - m) = Set.univ := by
  have mono : Monotone F := by
    apply monotone_nat_of_le_succ
    intro i
    induction i with
    | zero => exact inc
    | succ i ih =>
      intro y hy
      obtain ⟨x,hx,r⟩ := (step i y).mp hy
      exact (step _ _).mpr ⟨x,ih hx,r⟩
  have strict (i : ℕ) (ne : F i ≠ Set.univ) : F i ⊂ F (i+1) := by
    apply ssubset_of_subset_of_ne (mono (Nat.le_succ i))
    intro e
    have stable (k : ℕ) (h : i ≤ k) : F k = F i := by
      induction k,h using Nat.le_induction with
      | base => rfl
      | succ k _ ih =>
        ext y
        rw [step,ih]
        exact ((step _ _).symm.trans (by rw [← e]))
    obtain ⟨k,hk⟩ := eventual
    apply ne
    rcases le_total i k with h|h
    · exact (stable k h).symm.trans hk
    · exact Set.eq_univ_of_univ_subset (hk ▸ mono h)
  have count (i : ℕ) (ne : F i ≠ Set.univ) : m + i ≤ (F i).ncard := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      have prev : F i ≠ Set.univ :=
        fun e => ne (Set.eq_univ_of_univ_subset (e ▸ mono (Nat.le_succ i)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (Set.ncard_lt_ncard (strict _ prev)))
  by_contra ne
  have h := count _ ne
  have lt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne (Set.subset_univ _) ne)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at lt
  omega

namespace DGraph

variable {V E : Type*} [Fintype V] (D : DGraph V E) {s m : ℕ}

theorem multiples_all (h : D.Primitive) (pos : 0 < s) {u : V} (loop : D.WalkAt u u s) :
    ∀ y, D.WalkAt u y ((D.order-1)*s) := by
  let F := fun i : ℕ => {y | D.WalkAt u y (i*s)}
  have recu (i : ℕ) (y : V) : y ∈ F (i+1) ↔ ∃ x ∈ F i, D.WalkAt x y s := by
    simp only [F,Set.mem_setOf,Nat.succ_mul,walk_add]
  have init : F 0 = {u} := by ext; simp [F,walk_zero_iff,eq_comm]
  have inc : F 0 ⊆ F 1 := by
    rw [init,Set.singleton_subset_iff]
    simpa [F] using loop
  obtain ⟨k,p,t⟩ := h
  have full : F k = Set.univ :=
    Set.eq_univ_of_forall fun y => D.all_later p t (Nat.le_mul_of_pos_right k pos) u y
  have e := saturation (fun x y => D.WalkAt x y s) F recu inc ⟨k,full⟩
    (m := 1) (by simp [init])
  intro y
  exact Set.eq_univ_iff_forall.mp e y

theorem via_closed_walks (h : D.Primitive) (pos : 0 < s) (mp : 0 < m)
    (many : m ≤ {u | D.WalkAt u u s}.ncard) :
    D.AllAt (D.order-m+(D.order-1)*s) := by
  let F := fun i : ℕ => {x | ∃ u, D.WalkAt u u s ∧ D.WalkAt x u i}
  have recu (i : ℕ) (x : V) : x ∈ F (i+1) ↔ ∃ y ∈ F i, D.Arc x y := by
    simp only [F,Set.mem_setOf,walk_succ]
    constructor
    · rintro ⟨u,loop,y,a,w⟩
      exact ⟨y,⟨u,loop,w⟩,a⟩
    rintro ⟨y,⟨u,loop,w⟩,a⟩
    exact ⟨u,loop,y,a,w⟩
  have init : F 0 = {u | D.WalkAt u u s} := by ext; simp [F,walk_zero_iff]
  have inc : F 0 ⊆ F 1 := by
    rw [init]
    intro x hx
    change D.WalkAt x x s at hx
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨z,a,r⟩ := D.walk_succ.mp hx
    exact ⟨z,r.join (D.walk_one.mpr a),D.walk_one.mpr a⟩
  obtain ⟨u,hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (mp.trans_le many)
  obtain ⟨k,kp,all⟩ := h
  have full : F k = Set.univ := Set.eq_univ_of_forall fun x => ⟨u,hu,all x u⟩
  rw [← init] at many
  have e := saturation (fun y x => D.Arc x y) F recu inc ⟨k,full⟩ many
  intro x y
  obtain ⟨z,loop,w⟩ := Set.eq_univ_iff_forall.mp e x
  exact w.join (D.multiples_all ⟨k,kp,all⟩ pos loop y)

theorem closed_walk_count (c : Chain.CycleLength D.step s) :
    s ≤ {u | D.WalkAt u u s}.ncard := by
  classical
  obtain ⟨x,p,h,rfl⟩ := c
  have sub : (↑p.vertices.tail.toFinset : Set V) ⊆ {u | D.WalkAt u u p.length} := by
    intro z hz
    have m := List.mem_of_mem_tail (List.mem_toFinset.mp hz)
    obtain ⟨l,r,_,_,eq⟩ := p.split_at m
    exact ⟨r.append l,by rw [Chain.append_length,add_comm];simp [Chain.length,eq]⟩
  have le := Set.ncard_le_ncard sub
  rwa [Set.ncard_coe_finset,List.toFinset_card_of_nodup h.2.1,List.length_tail,
    Chain.length_vertices,Nat.add_sub_cancel] at le

theorem dulmage_mendelsohn (h : D.Primitive) (n : 2 ≤ D.order)
    (c : Chain.CycleLength D.step s) : D.exponent ≤ D.order + s*(D.order-2) := by
  obtain ⟨pos,le⟩ := c.bound
  change s ≤ D.order at le
  have a := D.via_closed_walks h pos pos (D.closed_walk_count c)
  rw [show D.order-1 = D.order-2+1 by omega,Nat.succ_mul,← add_assoc,
    add_right_comm (D.order-s),Nat.sub_add_cancel le,mul_comm] at a
  exact D.exponent_le (by omega) a

theorem wielandt (h : D.Primitive) (n : 2 ≤ D.order) :
    D.exponent ≤ (D.order-1)^2+1 := by
  obtain ⟨k,lt,c⟩ := D.short_cycle h n
  refine (D.dulmage_mendelsohn h n c).trans ?_
  have le := Nat.mul_le_mul_right (D.order-2) (show k ≤ D.order-1 by omega)
  rw [show D.order-1 = D.order-2+1 by omega] at le ⊢
  nlinarith [show D.order = D.order-2+2 by omega]

end DGraph

namespace Matrices

theorem wielandt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (h : Primitive A) (n : 2 ≤ Fintype.card V) :
    exponent A ≤ (Fintype.card V-1)^2+1 := by
  rw [exponent_eq A h.1 (associated_matches A)]
  exact (associated A).wielandt ((primitive_iff A h.1 (associated_matches A)).mp h) n

end Matrices
end Xu
