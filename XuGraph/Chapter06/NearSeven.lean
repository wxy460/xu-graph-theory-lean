import XuGraph.Chapter06.LoneTop

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {U : Finset V}

namespace EdgeTight
open FanPalette

theorem another_small (h : G.EdgeTight 7) (nx : (G.topNear 7 x).card + 2 ≤ G.degree x)
    (y : V) : ∃ u, G.Adj x u ∧ u ≠ y ∧ G.degree u < 7 := by
  have n := h.simple.split_near 7 x
  obtain ⟨u,a,b⟩ := fresh_one (show 2 ≤ (G.lowNear 7 x).card by omega) y
  obtain ⟨r,d⟩ := mem_lowNear.mp a
  exact ⟨u,r,b,lt_of_le_of_ne (h.bounded _) d⟩

theorem degree_four_one (h : G.EdgeTight 7) (dx : G.degree x = 4)
    (a : G.Adj x y) (dy : G.degree y = 6) : (G.sparseTop 7 1 x).Nonempty := by
  obtain ⟨_,p⟩ := a
  obtain ⟨_,o⟩ := h.obstacle p
  have s := start o
  obtain ⟨b,r⟩ := first_size o
  exact s.lone_top h (by omega) (by omega) (by rw [s.card]; omega) (by omega) (Subset.refl _)

theorem degree_four_two (h : G.EdgeTight 7) (dx : G.degree x = 4)
    (nx : (G.topNear 7 x).card ≤ 2) : 2 ≤ (G.sparseTop 7 1 x).card := by
  have n : (G.topNear 7 x).card + 2 ≤ G.degree x := by omega
  obtain ⟨y,a,_,p⟩ := h.another_small n x
  have z := h.adjacency a
  have q := card_le_card (erase_subset y (G.topNear 7 x))
  have dy : G.degree y = 6 := by omega
  obtain ⟨u,b,nu,r⟩ := h.another_small n y
  obtain ⟨_,xy⟩ := a
  obtain ⟨_,o⟩ := h.obstacle xy
  have s := start o
  obtain ⟨l,m⟩ := first_size o
  exact s.two_small h (by omega) (by omega) (by rw [s.card]; omega)
    (by rw [s.card]; split <;> omega) (.inl (by rw [s.card]; omega)) b nu r

theorem degree_five_two (h : G.EdgeTight 7) (dx : G.degree x = 5)
    (nx : (G.topNear 7 x).card ≤ 3) : 2 ≤ (G.sparseTop 7 2 x).card := by
  have n : (G.topNear 7 x).card + 2 ≤ G.degree x := by omega
  have m : ∃ y, G.Adj x y ∧ G.degree y < 7 ∧
      (G.degree y ≤ 5 ∨ ∀ w, G.Adj x w → 7 < G.degree w + 2) := by
    by_cases q : ∃ y, G.Adj x y ∧ G.degree y ≤ 5
    · obtain ⟨y,a,b⟩ := q
      exact ⟨y,a,by omega,.inl b⟩
    obtain ⟨y,a,_,d⟩ := h.another_small n x
    exact ⟨y,a,d,.inr (fun w b => by
      have : ¬G.degree w ≤ 5 := fun p => q ⟨w,b,p⟩
      omega)⟩
  obtain ⟨y,⟨_,xy⟩,dy,p⟩ := m
  obtain ⟨u,b,nu,r⟩ := h.another_small n y
  obtain ⟨_,o⟩ := h.obstacle xy
  have s := start o
  obtain ⟨l,m⟩ := first_size o
  exact s.two_small h (by omega) (by omega) (by rw [s.card]; omega)
    (by rw [s.card]; split <;> omega) (p.imp_left fun _ => by rw [s.card]; omega) b nu r

theorem tight_pair (h : G.EdgeTight 7) (a : G.Adj x y)
    (z : G.degree x + G.degree y ≤ 9) : (G.near x).erase y ⊆ G.sparseTop 7 2 x := by
  intro v m
  obtain ⟨n,b⟩ := mem_erase.mp m
  have bv := mem_near.mp b
  refine mem_sparseTop.mpr ⟨⟨bv,h.tight_neighbor a bv z n⟩,?_⟩
  have sub : G.lightNear 7 v ⊆ {x,y} := by
    intro t o
    obtain ⟨at',dt⟩ := mem_lightNear.mp o
    by_cases r : t = x
    · simp [r]
    by_cases j : t = y
    · simp [j]
    have p := (h.tight_path a bv at' z n r j).1
    omega
  exact (card_le_card sub).trans (by simpa using card_insert_le x ({y} : Finset V))

theorem tight_free (h : G.EdgeTight 7) (a : G.Adj x y) (b : G.Adj x v)
    (z : G.degree x + G.degree y ≤ 9) (n : v ≠ y) (p : ¬G.Adj y v) :
    G.degree v = 7 ∧ G.lightNear 7 v ⊆ {x} ∧
      (G.degree x < 7 → G.lowNear 7 v ⊆ {x}) := by
  have t {w : V} (l : G.Adj v w) (mw : w ≠ x) :=
    h.tight_path a b l z n mw (fun i => p (by rw [← i]; exact G.adj_symm l))
  refine ⟨h.tight_neighbor a b z n,?_,?_⟩
  · intro u m
    obtain ⟨j,d⟩ := mem_lightNear.mp m
    apply mem_singleton.mpr
    by_contra r
    have := (t j r).1
    omega
  intro d u m
  obtain ⟨j,l⟩ := mem_lowNear.mp m
  exact mem_singleton.mpr (by by_contra r; exact l ((t j r).2 d))

end EdgeTight

noncomputable def exclusiveNear (G : UGraph V E) (x y : V) :=
  (G.near x).erase y \ G.near y

omit [Fintype E] in
@[simp] theorem mem_exclusiveNear : v ∈ G.exclusiveNear x y ↔ v ≠ y ∧ G.Adj x v ∧ ¬G.Adj y v := by
  simp [exclusiveNear,and_assoc]

theorem Simple.exclusiveNear_size (s : G.Simple) (a : G.Adj x y) :
    G.degree x ≤ (G.exclusiveNear x y).card + G.degree y := by
  have sub : (G.near x).erase y ⊆ G.exclusiveNear x y ∪ (G.near y).erase x := by
    intro v p
    obtain ⟨n,z⟩ := mem_erase.mp p
    have b := mem_near.mp z
    by_cases m : G.Adj y v
    · exact mem_union_right _ (mem_erase.mpr ⟨(Loopless.ne s.1 b).symm,mem_near.mpr m⟩)
    exact mem_union_left _ (mem_exclusiveNear.mpr ⟨n,b,m⟩)
  have t := (card_le_card sub).trans (card_union_le _ _)
  have w := card_pos.mpr (show (G.near y).Nonempty from ⟨x,mem_near.mpr (G.adj_symm a)⟩)
  rw [card_erase_of_mem (mem_near.mpr a),card_erase_of_mem (mem_near.mpr (G.adj_symm a)),
    s.near_card,s.near_card] at t
  rw [s.near_card] at w
  omega

end Xu.UGraph
