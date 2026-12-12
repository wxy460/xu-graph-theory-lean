import XuGraph.Chapter03.SmoothVertex

namespace Xu.UGraph
open Finset
open scoped Classical
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} [Fintype V] [Fintype E]

theorem planar_small_order (h : G.order < 5) : G.Planar := by
  apply planar_iff_simple_parts.mpr
  intro F H _ s _
  exact (straight_four s (Nat.le_of_lt_succ h)).planar

omit [Fintype E] in
theorem five_nonplanar_complete (s : G.Simple) (p : G.Nonplanar) (h : G.order = 5) :
    G.Complete := by
  refine ⟨s,fun x y n => ?_⟩
  by_contra a
  exact p (straight_missing s h n a).planar

theorem low_degree_of_size [DecidableEq V] (d : ℕ) (m : 2 * G.size < G.order * d) :
    ∃ x, G.degree x < d := by
  by_contra! k
  have a : ∑ _ : V, d ≤ ∑ x : V, G.degree x := sum_le_sum (fun x _ => k x)
  rw [G.handshaking,sum_const,card_univ,smul_eq_mul] at a
  exact m.not_ge a

theorem two_neighbors_cover [DecidableEq V] (s : G.Simple) {x y : V} (a : G.Adj x y)
    (h : G.degree x < 3) : ∃ z, G.Adj x z ∧ ∀ w, G.Adj x w → w = y ∨ w = z := by
  let T := (G.toSimpleGraph s).neighborFinset x
  have k (z : V) : z ∈ T ↔ G.Adj x z := (G.toSimpleGraph s).mem_neighborFinset x z
  have m : T.card < 3 := by
    rw [G.simple_degree s] at h
    rwa [show T.card = _ from (G.toSimpleGraph s).card_neighborFinset_eq_degree x]
  have u : (T.erase y).card ≤ 1 := by rw [card_erase_of_mem ((k y).mpr a)];omega
  by_cases e : (T.erase y).Nonempty
  · obtain ⟨z,n⟩ := e
    refine ⟨z,(k _).mp (mem_of_mem_erase n),fun w v => or_iff_not_imp_left.mpr ?_⟩
    exact fun t => card_le_one.mp u w (mem_erase.mpr ⟨t,(k _).mpr v⟩) z n
  refine ⟨y,a,fun w v => .inl ?_⟩
  by_contra t
  exact e ⟨w,mem_erase.mpr ⟨t,(k _).mpr v⟩⟩

theorem small_edges_aux (k : ℕ) :
    ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V] [Fintype E],
      G.order < k → G.size < 9 → G.Planar := by
  induction k with
  | zero => intro V E G _ _ b;exact (Nat.not_lt_zero _ b).elim
  | succ k ih =>
    intro V E G _ _ b m
    by_contra p
    obtain ⟨F,H,i,s,j,q⟩ := Nonplanar.simple_part p
    letI := Fintype.ofFinite F
    have d : H.size < 9 := j.size.trans_lt m
    have n : H.order < k+1 := b
    rcases lt_trichotomy H.order 5 with h|h|h
    · exact q (planar_small_order h)
    · have r := complete_edge_number (five_nonplanar_complete s q h)
      rw [h] at r
      omega
    obtain ⟨x,l⟩ := low_degree_of_size (G := H) 3 (by omega)
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < H.order by omega)
    have ne := exists_ne x
    let K := H.dropVertex x ne
    letI := Fintype.ofFinite (H.offVertex x ne).verts
    letI := Fintype.ofFinite (H.offVertex x ne).edges
    have w : K.order < H.order :=
      Fintype.card_subtype_lt (p := (· ∈ (H.offVertex x ne).verts)) (x := x) (fun a => a rfl)
    have u : K.order < k := by omega
    apply q
    by_cases a : ∃ y, H.Adj x y
    · obtain ⟨y,r⟩ := a
      obtain ⟨z,t,c⟩ := two_neighbors_cover s r l
      let f : {v // v ≠ x} := ⟨y,(distinct_adj s r).symm⟩
      let g : {v // v ≠ x} := ⟨z,(distinct_adj s t).symm⟩
      apply H.planar_of_smooth x ne s f g c
      apply ih (H.smooth x ne f g) u
      have z : K.size < H.size := by
        obtain ⟨e,he⟩ := r
        exact Fintype.card_subtype_lt (p := (· ∈ (H.offVertex x ne).edges)) (x := e)
          (fun a => a x (by rw [Inc,he];simp) rfl)
      show Fintype.card (Option (H.offVertex x ne).edges) < 9
      rw [Fintype.card_option]
      change K.size+1 < 9
      omega
    apply H.planar_of_isolated x ne s (not_exists.mp a)
    apply ih _ u
    exact lt_of_le_of_lt (Fintype.card_subtype_le _) d

theorem planar_small_size (h : G.size < 9) : G.Planar :=
  small_edges_aux (G.order+1) _ (Nat.lt_succ_self _) h

theorem planar_small (h : G.size < 9 ∨ G.order < 5) : G.Planar :=
  h.elim planar_small_size planar_small_order

end Xu.UGraph
