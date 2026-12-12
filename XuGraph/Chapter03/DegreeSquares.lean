import XuGraph.Chapter03.PlaneDegrees

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section

theorem two_largest_bound {n x y m c : ℤ}
    (hc : c = 0 ∨ c = 1) (hn : 4 + c ≤ n) (hx : x < n) (hy : y ≤ x)
    (h1 : m ≤ y-3) (h2 : x+y+m ≤ 2*n-1) (h3 : c ≤ m) :
    x^2+y^2+(m+6+c)*(6*n-12-x-y)-(n-2)*((m+3)*(3+c))+62+2*c ≤ 2*(n+3)^2 := by
  have p := mul_nonneg (show 0 ≤ n-1-x by omega) (show 0 ≤ x-y by omega)
  have q := mul_nonneg (show 0 ≤ 2*n-2-x-y by omega) (show 0 ≤ y-3-m by omega)
  rcases hc with rfl|rfl
  · have r := mul_nonneg (show 0 ≤ 2*n-1-x-y-m by omega) (show 0 ≤ n-4 by omega)
    linarith
  have r := mul_nonneg (show 0 ≤ 2*n-2-x-y by omega) (show 0 ≤ n-5 by omega)
  linarith

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : UGraph V E}

theorem MaximalPlanar.squares (p : G.MaximalPlanar) {c : ℕ}
    (hc : c = 0 ∨ c = 1) (n : 4+c ≤ G.order) (h : ∀ v, 3+c ≤ G.degree v) :
    (∑ v, G.degree v ^ 2) + 62 + 2*c ≤ 2 * (G.order + 3) ^ 2 := by
  classical
  let d (v : V) : ℤ := G.degree v
  let N : ℤ := G.order
  let b : ℤ := c
  have cn : (univ : Finset V).card = G.order := card_univ
  obtain ⟨x,_,hi⟩ := exists_max_image univ d (univ_nonempty_iff.mpr G.vertices)
  let B := (univ : Finset V).erase x
  have bc : B.card + 1 = G.order := by
    dsimp [B];rw [card_erase_of_mem (mem_univ _)];omega
  obtain ⟨y,my,hj⟩ := exists_max_image B d (card_pos.mp (by omega))
  let S := B.erase y
  have sc : S.card + 2 = G.order := by dsimp [S];rw [card_erase_of_mem my];omega
  let m := min (d y - 3) (2*N-1-d x-d y)
  have j (z : V) (mz : z ∈ S) : d z - 3 ≤ m := by
    obtain ⟨zy,zx⟩ := mem_erase.mp mz
    have l := p.2.1.three_degrees p.1 (by omega) (mem_erase.mp my).1.symm
      (mem_erase.mp zx).1.symm zy.symm
    apply le_min (sub_le_sub (hj z zx) le_rfl)
    dsimp [d,N]
    omega
  have lb (z : V) : b ≤ d z - 3 := by
    dsimp [d,b]
    have := h z
    omega
  obtain ⟨w,mw⟩ := card_pos.mp (show 0 < S.card by omega)
  have hx : G.degree x < G.order := by
    rw [G.simple_degree p.1]
    exact (G.toSimpleGraph p.1).degree_lt_card_verts _
  have top := two_largest_bound (n := N) (m := m) (x := d x) (y := d y) (c := b)
    (by dsimp [b];omega) (by dsimp [N,b];omega) (by dsimp [d,N];omega)
    (hi y (mem_univ _)) (min_le_left ..) (by have := min_le_right (d y-3) (2*N-1-d x-d y);omega)
    ((lb w).trans (j w mw))
  have tail : ∑ z ∈ S, d z ^ 2 ≤ ∑ z ∈ S, ((m+6+b)*d z - (m+3)*(3+b)) := by
    apply sum_le_sum
    intro z mz
    have u := j z mz
    have v := lb z
    linarith [mul_nonneg (show 0 ≤ m+3-d z by omega) (show 0 ≤ d z-(3+b) by omega)]
  have sumd : ∑ z, d z = 6*N-12 := by
    have r := G.handshaking
    have l := p.edges (by omega)
    dsimp [d,N]
    rw [← Nat.cast_sum,r]
    omega
  have sumS : ∑ z ∈ S, d z = 6*N-12-d x-d y := by
    have a : ∑ z ∈ B, d z + d x = ∑ z, d z := sum_erase_add _ _ (mem_univ _)
    have t : ∑ z ∈ S, d z + d y = ∑ z ∈ B, d z := sum_erase_add _ _ my
    omega
  have cS : (S.card : ℤ) = N-2 := by dsimp [N];omega
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cS,sumS] at tail
  have t : ∑ z, d z^2 + 62 + 2*b ≤ 2*(N+3)^2 := by
    rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ _ my]
    change (∑ z ∈ S, d z^2) + d y^2 + d x^2 + 62 + 2*b ≤ _
    linarith
  dsimp [N,b,d] at t
  exact_mod_cast t

theorem Planar.squares (p : G.Planar) (s : G.Simple) (n : 4 ≤ G.order) :
    (∑ v, G.degree v ^ 2) + 62 ≤ 2 * (G.order + 3) ^ 2 := by
  obtain ⟨_,T,H,i,m,a⟩ := (triangulates_iff s p).mpr (by omega)
  letI := Fintype.ofFinite T
  have b : ∑ z, G.degree z ^ 2 ≤ ∑ z, H.degree z ^ 2 :=
    sum_le_sum fun z _ => Nat.pow_le_pow_left (a.degree z) 2
  exact le_trans (Nat.add_le_add_right b 62) (m.squares (c := 0) (.inl rfl) n (m.degree_three n))

theorem Planar.squares_gap (p : G.Planar) (s : G.Simple) (d : 4 ≤ G.minDegree) :
    (∑ v, G.degree v ^ 2) + 64 ≤ 2 * (G.order + 3) ^ 2 := by
  have j (z : V) : 4 ≤ G.degree z := d.trans (inf'_le _ (mem_univ z))
  obtain ⟨x⟩ := G.vertices
  have n : 5 ≤ G.order := by
    have r := j x
    rw [G.simple_degree s] at r
    exact r.trans_lt ((G.toSimpleGraph s).degree_lt_card_verts _)
  obtain ⟨_,T,H,i,m,a⟩ := (triangulates_iff s p).mpr (by omega)
  letI := Fintype.ofFinite T
  have b : ∑ z, G.degree z ^ 2 ≤ ∑ z, H.degree z ^ 2 :=
    sum_le_sum fun z _ => Nat.pow_le_pow_left (a.degree z) 2
  have r := m.squares (c := 1) (.inr rfl) n (fun z => (j z).trans (a.degree z))
  change _ ≤ 2 * (G.order + 3) ^ 2 at r
  omega

theorem Planar.squares_strict (p : G.Planar) (s : G.Simple) (d : 4 ≤ G.minDegree) :
    (∑ v, G.degree v ^ 2) + 62 < 2 * (G.order + 3) ^ 2 := by
  have := p.squares_gap s d
  omega

end
end Xu.UGraph
