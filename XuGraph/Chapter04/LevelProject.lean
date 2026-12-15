import XuGraph.Chapter04.LevelPotentials
import XuGraph.Chapter04.LevelCorners

namespace Xu.Tiling
open Finset LevelSearch LevelSearch.Reduced
noncomputable section
variable {E V : Type*} [Fintype E] {R : Squared E} {n m : ℕ}
variable {t : List Arc} {z : List ℤ} {keep : Bands → Bool} {d : ℝ} {p : ℕ → ℕ}

namespace Squared
namespace Wiring
variable (L : R.Wiring V) [LinearOrder V] (f : V ≃o Fin (n+1))

theorem missing_edge (s : StrictMono L.y) (k : ∀ i, (R.tile i).side < R.height) :
    (0,n) ∉ L.indexed f := by
  intro a
  obtain ⟨i,_,e⟩ := mem_image.mp a
  have w := L.gap_index f i
  rw [e,gap,(L.ends f s).1,(L.ends f s).2,sub_zero] at w
  exact (k i).ne w.symm

theorem reduced_width (a : R.Perfect) (s : StrictMono L.y)
    (g : Numbered (L.indexed f) n p t) (u : Scaled n (L.positions f) p z d) :
    R.width = d * (record t z).width := by
  have H := L.shape f a s (le_refl R.order)
  have y := transfer_sum H g z (Nat.zero_le n)
  rw [g.first] at y
  change R.width = d * ↑(t.map (balance z 0)).sum
  rw [← L.first_total f a s,y,mul_sum]
  refine sum_congr rfl ?_
  intro e w
  obtain ⟨b,c⟩ := H.ordered e w
  rw [term,term,gap,gap,u.2 _ c,u.2 _ (b.le.trans c)]
  simp only [mul_sub,mul_ite,mul_zero]

theorem reduced_projection (a : R.Perfect) (s : StrictMono L.y)
    (g : Numbered (L.indexed f) n p t) (u : Scaled n (L.positions f) p z d) :
    R.Projection (record t z) d := by
  have H := L.shape f a s (le_refl R.order)
  have atTile (i : E) : R.Matches d i (dataAt z (rename p (L.index f i))) := by
    have l : L.index f i ∈ L.indexed f := mem_image_of_mem _ (mem_univ i)
    obtain ⟨b,c⟩ := H.ordered _ l
    obtain ⟨side,top⟩ := u.gap _ b c (monotone_pos (L.y_ordered f s))
    rw [L.gap_index] at side
    change L.positions f (f (L.graph.tail i)).val = _ at top
    rw [L.positions_label,L.y_tail] at top
    exact ⟨top,side⟩
  refine ⟨u.1,L.reduced_width f a s g u,?_,?_,?_⟩
  · rw [← (L.ends f s).2,u.2 n le_rfl,place,g.last];rfl
  · intro i
    have b : rename p (L.index f i) ∈ t := by
      rw [← List.mem_toFinset,renamed H g]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
    exact ⟨_,List.mem_map_of_mem b,atTile i⟩
  intro v b
  obtain ⟨e,k,rfl⟩ := List.mem_map.mp b
  rw [← List.mem_toFinset,renamed H g] at k
  obtain ⟨e,w,rfl⟩ := mem_image.mp k
  obtain ⟨i,_,rfl⟩ := mem_image.mp w
  exact ⟨i,atTile i⟩

theorem reduced (a : R.Perfect) (s : StrictMono L.y) (h : Profile (L.indexed f) m n 2)
    (k : ∀ i, (R.tile i).side < R.height) (u : 0 < n)
    (results : Enough keep m n) : ∃ b, keep b ∧ ∃ d, R.Projection b d := by
  obtain ⟨t,v,p,g⟩ := reduce h u (L.missing_edge f s k)
  obtain ⟨z,b⟩ := results _ v (labels_length h g) (labels_bounded h.toPlausible g)
  obtain ⟨l,j⟩ := L.ends f s
  have e : 0 < L.positions f n := j.symm ▸ R.tiling.tall
  obtain ⟨d,r⟩ := recover h.toPlausible g b (L.harmonic f a s) l e
  have ad := suitable h.toPlausible g r (monotone_pos (L.y_ordered f s)) (L.different f a)
  exact ⟨_,b.keep_if ad,d,L.reduced_projection f a s g r⟩

end Wiring

theorem reduced_levels (a : R.Perfect) (k : R.order = m)
    (w : ∀ i, (R.tile i).side < R.width) (h : ∀ i, (R.tile i).side < R.height)
    (r : ∀ j, 0 < j → 3 * (j-1) + 4 ≤ 2*m → j+1 = #R.heights → Enough keep m j) :
    ∃ B, keep B ∧ ∃ d, R.Projection B d := by
  classical
  letI : Fintype (Set.range R.ordinate) := Fintype.ofFinite _
  obtain ⟨u,v⟩ := R.levels.terminals w
  obtain ⟨n,g⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := Set.range R.ordinate)).ne'
  let f := (Fintype.orderIsoFinOfCardEq (Set.range R.ordinate) g).symm
  have s : StrictMono R.levels.y := fun _ _ b => b
  have pf := R.levels.profile f a s k u v
  have ne := f.injective.ne R.levels.distinct
  obtain ⟨b,c⟩ := R.levels.position_endpoints f s
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => ne (Fin.ext (b.trans (c.trans e).symm))
  exact R.levels.reduced f a s pf h pos (r _ pos (pf.bound_levels pos)
    (g.symm.trans R.heights_size))

end Squared
end
end Xu.Tiling
