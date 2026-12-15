import XuGraph.Chapter06.TightPaths

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

namespace FanPalette

theorem absent (s : G.FanPalette e c x y A B L) [Finite E] (n : A.Nonempty)
    (hf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (q : c f ∈ B) (out : v ∉ L)
    (z : G.Missing (apartEdge e) c v i) : i ∉ A ∪ B := by
  obtain ⟨_,ha⟩ := n
  have h := s.star hf xf q
  intro m
  rcases mem_union.mp m with m|m
  · exact s.obstacle.disjoint_center h (s.free m) z
  obtain ⟨w,l,r,t⟩ := s.held m
  exact out ((s.obstacle.disjoint_leaves (s.free ha) r h t z) ▸ l)

theorem distinct (s : G.FanPalette e c x y A B L)
    (n : v ≠ w) (mf : f ∈ apartEdge e) (mg : g ∈ apartEdge e)
    (r : G.ends f = s(t,v)) (z : G.ends g = s(t,w)) : c f ≠ c g := by
  intro e
  have d : f = g := s.obstacle.proper mf mg
    (show G.Inc f t by simp [Inc,r]) (show G.Inc g t by simp [Inc,z]) e
  have b : G.Inc g v := d ▸ (show G.Inc f v by simp [Inc,r])
  simp [Inc,z,n,(s.obstacle.loops.ne (show G.Adj t v from ⟨f,r⟩)).symm] at b

theorem rest_one (h : k ≤ D.card + 1) (b : i ∉ D) (n : j ≠ i) : j ∈ D := by
  by_contra j'
  have q := card_le_univ (insert j (insert i D))
  rw [Fintype.card_fin,card_insert_of_notMem (by simp [n,j']),card_insert_of_notMem b] at q
  omega

theorem rest_two (h : k ≤ D.card + 2) (p : i ∉ D) (q : j ∉ D) (n : i ≠ j)
    (r : a ≠ i) (w : a ≠ j) : a ∈ D := by
  have m : k ≤ (insert i D).card + 1 := by rw [card_insert_of_notMem p]; omega
  exact (mem_insert.mp (rest_one m (by simp [n.symm,q]) w)).resolve_left r

variable [Fintype E] [DecidableEq V]

theorem outside_two (s : G.FanPalette e c x y A B L) (n : A.Nonempty)
    (h : k ≤ (A ∪ B).card + 2)
    (hf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (q : v ∉ L)
    (hg : g ∈ apartEdge e) (xg : G.ends g = s(x,w)) (qw : w ∉ L)
    (a : G.degree v + 2 ≤ k) (b : G.degree w < k) (m : w ≠ v) :
    c f ∉ A ∪ B := by
  intro e'
  have p := s.neighbor hf xf e'
  have d := s.extend hf xf p
  have r : Disjoint (A ∪ B) (G.omittedColors (apartEdge e) c v) :=
    disjoint_left.mpr fun _ i t => s.absent n hf xf p q (mem_omittedColors.mp t) i
  have u : A ∪ (B ∪ G.omittedColors (apartEdge e) c v) = univ := by
    rw [← union_assoc]
    apply eq_univ_of_card
    have l := missing_degree s.obstacle.loops (apartEdge e) c v
    have z := card_le_univ (A ∪ B ∪ G.omittedColors (apartEdge e) c v)
    rw [card_union_of_disjoint r,Fintype.card_fin] at z ⊢
    omega
  have dw := d.adjacent n hg xg (d.neighbor hg xg (by rw [u]; exact mem_univ _))
    (by simp [qw,m])
  rw [u,card_univ,Fintype.card_fin] at dw
  omega

theorem two_missing (l : G.Loopless) (h : k ≤ D.card + 2) (d : G.degree t + 3 ≤ k)
    (m : f ∈ apartEdge e) (o : G.Inc f t) (r : c f ∉ D) :
    ∃ i ∈ D, G.Missing (apartEdge e) c t i ∧
      ∃ j ∈ D, G.Missing (apartEdge e) c t j ∧ j ≠ i := by
  let M := G.omittedColors (apartEdge e) c t
  have j : c f ∉ M := fun h => mem_omittedColors.mp h m o rfl
  have a := card_le_univ (insert (c f) (D ∪ M))
  rw [Fintype.card_fin,card_insert_of_notMem (by simp [j,r])] at a
  have b := card_union_add_card_inter D M
  have n : k ≤ M.card + G.degree t := missing_degree l _ _ _
  obtain ⟨i,p,z,q,s⟩ := one_lt_card.mp (by omega : 1 < (D ∩ M).card)
  rw [mem_inter] at p q
  exact ⟨i,p.1,mem_omittedColors.mp p.2,z,q.1,mem_omittedColors.mp q.2,s.symm⟩

end FanPalette

end Xu.UGraph
