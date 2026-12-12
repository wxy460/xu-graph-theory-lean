import XuGraph.Chapter02.SubtreeHelly

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y z u v : V}

noncomputable def steps (x y : V) := (G.distance x y).toNat

theorem steps_distance (c : G.Connected) (x y : V) : (G.steps x y : ℕ∞) = G.distance x y :=
  ENat.coe_toNat (Chain.distance_finite.mpr (Chain.of_reach (c x y)))

theorem steps_eq_zero (c : G.Connected) : G.steps x y = 0 ↔ x = y := by
  rw [← Chain.distance_zero (R := G.step)]
  change G.steps x y = 0 ↔ G.distance x y = 0
  rw [← G.steps_distance c x y]
  simp

theorem steps_symm (x y : V) : G.steps x y = G.steps y x := by
  rw [steps,G.distance_symm];rfl

theorem steps_of_trail (h : G.Forest) (p : G.Walk x y) (tr : p.Trail) :
    G.steps x y = p.length := by simp [steps,G.trail_distance h p tr]

theorem steps_at (h : G.Forest) (p : G.Walk x y) (tr : p.Trail) (m : z ∈ p.vertices) :
    G.steps x y = G.steps x z + G.steps z y := by
  obtain ⟨l,r,rfl⟩ := p.split_vertex m
  rw [G.steps_of_trail h _ tr,Chain.append_length]
  rw [Chain.Trail,Chain.append_edges,List.nodup_append'] at tr
  rw [G.steps_of_trail h l tr.1,G.steps_of_trail h r tr.2.1]

theorem steps_injective (h : G.Tree) (p : G.Walk x y) (tr : p.Trail)
    (a : u ∈ p.vertices) (b : v ∈ p.vertices) (eq : G.steps x u = G.steps x v) : u = v := by
  have i := G.steps_at h.2 p tr a
  have j := G.steps_at h.2 p tr b
  obtain ⟨l,r,rfl⟩ := p.split_vertex a
  rw [Chain.Trail,Chain.append_edges,List.nodup_append'] at tr
  rcases (Chain.mem_append ..).mp b with m|m
  · have := G.steps_at h.2 l tr.1 m
    exact ((G.steps_eq_zero h.1).mp (show G.steps v u = 0 by omega)).symm
  have := G.steps_at h.2 r tr.2.1 m
  exact (G.steps_eq_zero h.1).mp (by omega)

variable [Fintype V]

theorem median (h : G.Tree) (p : G.Walk x y) (tr : p.Trail) (z : V) :
    ∃ m ∈ p.vertices, G.steps x y = G.steps x m + G.steps m y ∧
      G.steps x z = G.steps x m + G.steps m z ∧
      G.steps y z = G.steps m y + G.steps m z := by
  obtain ⟨q,a⟩ := (G.path_iff_reach x z).mpr (h.1 x z)
  obtain ⟨t,b⟩ := (G.path_iff_reach y z).mpr (h.1 y z)
  let A : Fin 3 → Set V := ![{v | v ∈ p.vertices},{v | v ∈ q.vertices},{v | v ∈ t.vertices}]
  have j (i : Fin 3) : G.Joined (A i) := by
    fin_cases i
    · exact G.walk_joined p
    · exact G.walk_joined q
    exact G.walk_joined t
  have pair (i k : Fin 3) : (A i ∩ A k).Nonempty := by
    fin_cases i <;> fin_cases k
    · exact ⟨x,p.start_mem,p.start_mem⟩
    · exact ⟨x,p.start_mem,q.start_mem⟩
    · exact ⟨y,p.end_mem,t.start_mem⟩
    · exact ⟨x,q.start_mem,p.start_mem⟩
    · exact ⟨x,q.start_mem,q.start_mem⟩
    · exact ⟨z,q.end_mem,t.end_mem⟩
    · exact ⟨y,t.start_mem,p.end_mem⟩
    · exact ⟨z,t.end_mem,q.end_mem⟩
    exact ⟨z,t.end_mem,t.end_mem⟩
  obtain ⟨m,u⟩ := G.helly_on h.2 univ A (fun _ _ _ => mem_univ _) j pair
  have l : m ∈ p.vertices := Set.mem_iInter.mp u 0
  have r : m ∈ q.vertices := Set.mem_iInter.mp u 1
  have w : m ∈ t.vertices := Set.mem_iInter.mp u 2
  exact ⟨m,l,G.steps_at h.2 p tr l,G.steps_at h.2 q a.1 r,
    by rw [G.steps_symm m y];exact G.steps_at h.2 t b.1 w⟩

theorem short_from_both (h : G.Tree) (k : ℕ) (dist : 2*k-3 ≤ G.steps x y) :
    #{z | G.steps x z < k ∧ G.steps y z < k} ≤ 2 := by
  obtain ⟨p,t⟩ := (G.path_iff_reach x y).mpr (h.1 x y)
  let S := univ.filter fun z => G.steps x z < k ∧ G.steps y z < k
  have close (v) (m : v ∈ S) : v ∈ p.vertices ∧ k-2 ≤ G.steps x v ∧ G.steps x v < k := by
    obtain ⟨z,n,i,a,b⟩ := G.median h p t.1 v
    obtain ⟨l,r⟩ := (mem_filter.mp m).2
    have eq : z = v := (G.steps_eq_zero h.1).mp (by omega)
    exact ⟨eq ▸ n,by omega,l⟩
  let f := fun v => G.steps x v - (k-2)
  have inj : Set.InjOn f ↑S := by
    intro a l b r e
    obtain ⟨u,i,_⟩ := close a l
    obtain ⟨v,j,_⟩ := close b r
    unfold f at e
    exact G.steps_injective h p t.1 u v (by omega)
  have sub : S.image f ⊆ range 2 := by
    intro i m
    obtain ⟨a,l,rfl⟩ := mem_image.mp m
    have := (close a l).2
    apply mem_range.mpr
    unfold f
    omega
  have eq := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at eq

noncomputable def longPairs (k : ℕ) : Finset (Sym2 V) := by
  classical
  exact univ.filter fun a => ∃ x y, a = s(x,y) ∧ ∃ p : G.Walk x y, p.Path ∧ k ≤ p.length

theorem long_paths_count (h : G.Tree) (k : ℕ) (hk : 3 ≤ k)
    (hd : ((2*k-3 : ℕ) : ℕ∞) ≤ G.diameter) : G.order - k ≤ (G.longPairs k).card := by
  classical
  obtain ⟨x,y,eq⟩ := Chain.diametral G.step G.vertices
  have dist : 2*k-3 ≤ G.steps x y := by
    rw [← ENat.coe_le_coe,G.steps_distance h.1]
    exact hd.trans_eq eq.symm
  let B := univ.filter fun z => G.steps x z < k ∧ G.steps y z < k
  have small : B.card ≤ 2 := G.short_from_both h k dist
  let S := (insert y B)ᶜ
  let endpt (z) := if k ≤ G.steps x z then x else y
  let f (z) := s(z,endpt z)
  have far (z) (n : z ∈ S) : k ≤ G.steps (endpt z) z := by
    have out := mem_compl.mp n
    unfold endpt
    split
    · assumption
    next lt =>
      by_contra! b
      exact out (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge lt,b⟩))
  have mem (z) (m : z ∈ S) : f z ∈ G.longPairs k := by
    obtain ⟨p,t⟩ := (G.path_iff_reach z (endpt z)).mpr (h.1 _ _)
    have le := far z m
    rw [G.steps_symm,G.steps_of_trail h.2 p t.1] at le
    exact mem_filter.mpr ⟨mem_univ _,_,_,rfl,p,t,le⟩
  have inj : Set.InjOn f ↑S := by
    intro u a v b e
    rcases Sym2.eq_iff.mp e with ⟨g,_⟩|⟨i,j⟩
    · exact g
    have l : u ≠ y := fun e => mem_compl.mp a (mem_insert.mpr (Or.inl e))
    have r : v ≠ y := fun e => mem_compl.mp b (mem_insert.mpr (Or.inl e))
    unfold endpt at i j
    split at i
    · split at j
      · exact i.trans j
      exact (r j.symm).elim
    exact (l i).elim
  have n : G.order - k ≤ S.card := by
    rw [show S = _ from rfl,card_compl]
    have le := card_insert_le y B
    unfold order
    omega
  exact n.trans (card_le_card_of_injOn f (fun z m => mem z m) inj)

end Xu.UGraph
