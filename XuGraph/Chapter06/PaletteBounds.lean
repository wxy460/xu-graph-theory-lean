import XuGraph.Chapter06.FanEndpoint

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {u v w t : V} {g : E} {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}
  {d : E → Fin k} {p : G.Walk u w}

namespace FanPalette
open Finset

theorem card (s : G.FanPalette e c x y A B L) :
    (A ∪ B).card = A.card + B.card :=
  card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b => s.disjoint a b)

theorem neighbor (s : G.FanPalette e c x y A B L) (hf : f ∈ apartEdge e)
    (xf : G.ends f = s(x,v)) (q : c f ∈ A ∪ B) : c f ∈ B :=
  (Finset.mem_union.mp q).resolve_left fun m => s.free m hf (by simp [Inc,xf]) rfl

theorem bound (h : ∀ ⦃i⦄, i ∈ D → ¬G.Missing (apartEdge e) c t i)
    [Fintype E] [DecidableEq V] (l : G.Loopless) : D.card ≤ G.degree t := by
  have u := missing_degree l (apartEdge e) c t
  have a : Disjoint D (G.omittedColors (apartEdge e) c t) :=
    Finset.disjoint_left.mpr fun _ q p => h q (mem_omittedColors.mp p)
  have b := card_le_univ (D ∪ G.omittedColors (apartEdge e) c t)
  rw [card_union_of_disjoint a,Fintype.card_fin] at b
  omega

variable [Fintype E] [DecidableEq V]

theorem adjacent (s : G.FanPalette e c x y A B L) (ha : A.Nonempty)
    (hf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (q : c f ∈ B) (n : v ∉ L) :
    (A ∪ B).card ≤ G.degree v := by
  obtain ⟨a,p⟩ := ha
  have d := s.star hf xf q
  refine bound (e := e) (c := c) ?_ s.obstacle.loops
  intro i r m
  rcases Finset.mem_union.mp r with h|h
  · exact s.obstacle.disjoint_center d (s.free h) m
  obtain ⟨z,l,b,w⟩ := s.held h
  exact n ((s.obstacle.disjoint_leaves (s.free p) b d w m) ▸ l)

theorem after_two (s : G.FanPalette e c x y A B L) (ha : 2 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (gc : c g ∈ A ∪ B) :
    (A ∪ B).card ≤ G.degree t :=
  bound (e := e) (c := c) (fun _ l m => s.path ha mf xf mg tg nt out fb gc m l)
    s.obstacle.loops

theorem after_one (s : G.FanPalette e c x y A B L) (ha : A.Nonempty)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (gc : c g ∈ A ∪ B) :
    (A ∪ B).card ≤ G.degree t + 1 := by
  let C := A ∪ B
  let M := G.omittedColors (apartEdge e) c t
  have n : (C ∩ M).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i q j r
    obtain ⟨ai,mi⟩ := Finset.mem_inter.mp q
    obtain ⟨aj,mj⟩ := Finset.mem_inter.mp r
    by_contra ne
    exact s.pair_path ha mf xf mg tg nt out fb gc aj (mem_omittedColors.mp mj)
      ai (mem_omittedColors.mp mi) ne
  have u : k ≤ M.card + G.degree t := missing_degree s.obstacle.loops _ _ _
  have q := card_le_univ (C ∪ M)
  rw [Fintype.card_fin] at q
  have h := card_union_add_card_inter C M
  change C.card ≤ _
  omega

theorem first_size (o : G.EdgeObstacle Set.univ e c x y) :
    k+1 ≤ (G.omittedColors (apartEdge e) c x).card + G.degree x ∧
    k+1 ≤ (G.omittedColors (apartEdge e) c y).card + G.degree y :=
  ⟨missing_strict o.loops _ c (by simp [Inc,o.ends]),missing_strict o.loops _ c (by simp [Inc,o.ends])⟩

theorem full (o : G.EdgeObstacle Set.univ e c x y) (h : G.degree x + G.degree y ≤ k+2) :
    G.omittedColors (apartEdge e) c x ∪ G.omittedColors (apartEdge e) c y = Finset.univ := by
  apply eq_univ_of_card
  rw [(start o).card,Fintype.card_fin]
  have a := card_le_univ (G.omittedColors (apartEdge e) c x ∪ G.omittedColors (apartEdge e) c y)
  rw [(start o).card,Fintype.card_fin] at a
  have m := first_size o
  omega

end FanPalette

end Xu.UGraph
