import XuGraph.Chapter06.FullArm

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

variable [Fintype V] [Fintype E] [DecidableEq V]
variable {U : Finset V}

noncomputable def lightNear (G : UGraph V E) (k : ℕ) (v : V) :=
  (G.near v).filter fun t => G.degree t + 2 ≤ k

noncomputable def sparseTop (G : UGraph V E) (k m : ℕ) (x : V) :=
  (G.topNear k x).filter fun v => (G.lightNear k v).card ≤ m

@[simp] theorem mem_lightNear : t ∈ G.lightNear k v ↔ G.Adj v t ∧ G.degree t + 2 ≤ k := by
  simp [lightNear]

@[simp] theorem mem_sparseTop :
    v ∈ G.sparseTop k m x ↔ (G.Adj x v ∧ G.degree v = k) ∧ (G.lightNear k v).card ≤ m := by
  simp [sparseTop]

theorem light_bound (G : UGraph V E) (k : ℕ) (x v : V) (U : Finset V) :
    (G.lightNear k v).card ≤ (G.minorTips k x v U).card + 1 +
      (U.filter fun t => G.degree t + 2 ≤ k).card := by
  have h : G.lightNear k v ⊆ insert x (G.minorTips k x v U) ∪ U.filter fun t => G.degree t + 2 ≤ k := by
    intro t m
    obtain ⟨a,b⟩ := mem_lightNear.mp m
    by_cases u : t ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨u,b⟩)
    apply mem_union_left
    by_cases e : t = x
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_minorTips.mpr ⟨a,e,u,b⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _))

namespace FanPalette

noncomputable def active (G : UGraph V E) (e : E) (c : E → Fin k) (x : V) (B : Finset (Fin k)) :=
  Finset.univ.filter fun v => ∃ f ∈ apartEdge e, G.ends f = s(x,v) ∧ c f ∈ B

@[simp] theorem mem_active :
    v ∈ active G e c x B ↔ ∃ f ∈ apartEdge e, G.ends f = s(x,v) ∧ c f ∈ B :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem active_count (s : G.FanPalette e c x y A B L) (simple : G.Simple) :
    B.card ≤ (active G e c x B).card := by
  have sub : B ⊆ ((active G e c x B).biUnion (G.bundle x)).image c := by
    intro i r
    obtain ⟨z,_,q,a⟩ := s.held r
    obtain ⟨f,m,w,h,_,p,_⟩ := s.obstacle.expand q a
    have u : w ∈ active G e c x B := mem_active.mpr
      ⟨f,m,h,by rwa [p]⟩
    exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨w,u,mem_filter.mpr ⟨mem_univ _,h⟩⟩,p⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum (s := active G e c x B) (fun v _ => simple.bundle_le x v))

theorem not_active (s : G.FanPalette e c x y A B L) (simple : G.Simple) :
    y ∉ active G e c x B := by
  intro m
  obtain ⟨_,p,t,_⟩ := mem_active.mp m
  exact p.2 (simple.2 (t.trans s.obstacle.ends.symm))

theorem active_left (s : G.FanPalette e c x y A B L) (simple : G.Simple)
    (yl : y ∈ U) (nb : U.card + 1 ≤ B.card) : 2 ≤ (active G e c x B \ U).card := by
  have h := s.active_count simple
  have r := s.not_active simple
  have z : active G e c x B ⊆ (active G e c x B \ U) ∪ U.erase y := by
    intro w m
    by_cases p : w ∈ U
    · exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; exact r m,p⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,p⟩)
  have j := (card_le_card z).trans (card_union_le _ _)
  rw [card_erase_of_mem yl] at j
  have l := card_pos.mpr (show U.Nonempty from ⟨y,yl⟩)
  omega

omit [Fintype V] in
theorem grow (s : G.FanPalette e c x y A B L) (ha : A.Nonempty)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (fb : c f ∈ B) (out : v ∉ L) :
    B.card + k ≤ (B ∪ G.omittedColors (apartEdge e) c v).card + G.degree v := by
  have h : Disjoint B (G.omittedColors (apartEdge e) c v) :=
    disjoint_left.mpr fun _ l m => s.absent ha mf xf fb out (mem_omittedColors.mp m)
      (mem_union_right _ l)
  rw [card_union_of_disjoint h]
  have z := missing_degree s.obstacle.loops (apartEdge e) c v
  omega

end FanPalette

end Xu.UGraph
