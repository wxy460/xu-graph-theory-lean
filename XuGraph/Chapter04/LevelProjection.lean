import XuGraph.Chapter04.LevelWiring

namespace Xu.Tiling
open Finset
noncomputable section
open LevelSearch
variable {E V : Type*} [Fintype E] {R : Squared E} {n m r : ℕ}

namespace Squared

def Matches (R : Squared E) (d : ℝ) (i : E) (v : ℤ × ℤ) :=
  (R.tile i).top = d * v.1 ∧ (R.tile i).side = d * v.2

structure Projection (R : Squared E) (b : Bands) (d : ℝ) : Prop where
  positive : 0 < d
  wide : R.width = d * b.width
  high : R.height = d * b.height
  forward : ∀ i, ∃ v ∈ b.intervals, R.Matches d i v
  back : ∀ v ∈ b.intervals, ∃ i, R.Matches d i v

variable {keep : Bands → Bool}

namespace Wiring
variable (L : R.Wiring V) [LinearOrder V] (f : V ≃o Fin (n+1))

theorem at_interval (d : ℝ) (z : List ℤ)
    (u : ∀ i ≤ n, L.positions f i = d * LevelSearch.height z i) (i : E) :
    R.Matches d i (LevelSearch.height z (L.index f i).1,difference z (L.index f i)) := by
  have l (v) : L.y v = d * LevelSearch.height z (f v).val :=
    (L.positions_label f _).symm.trans (u _ (Nat.le_of_lt_succ (f v).isLt))
  constructor
  · exact (L.y_tail i).symm.trans (l _)
  change (R.tile i).side = d * ↑(difference z (L.index f i))
  rw [difference,Int.cast_sub,mul_sub]
  simp only [index,← l,L.y_head,L.y_tail,Tile.bottom,add_sub_cancel_left]

theorem projection (p : R.Perfect) (s : StrictMono L.y) (c : Profile (L.indexed f) m n r)
    (found : AllFound keep m n r) : ∃ b, keep b ∧ ∃ d, R.Projection b d := by
  obtain ⟨t,l,nd,g⟩ := c.found
  obtain ⟨z,v⟩ := found t l
  obtain ⟨a,b⟩ := L.ends f s
  have q : 0 < L.positions f n := b.symm ▸ R.tiling.tall
  have w := pattern v nd (g.symm ▸ c.toPlausible) (g.symm ▸ L.harmonic f p s)
    (g.symm ▸ L.different f p) (L.y_ordered f s) a q
  obtain ⟨h,d,hd,u⟩ := w
  refine ⟨bands n t z,h,d,hd,L.scaled_width f p s nd g u,b.symm.trans (u _ le_rfl),?_,?_⟩
  · intro i
    have m : L.index f i ∈ t := List.mem_toFinset.mp (by
      rw [g];exact mem_image_of_mem _ (mem_univ _))
    exact ⟨_,List.mem_map_of_mem m,L.at_interval f d z u i⟩
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  rw [← List.mem_toFinset,g] at he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ⟨i,L.at_interval f d z u i⟩

theorem classified [Fintype V] (p : R.Perfect) (s : StrictMono L.y) (k : R.order = m)
    (b : r ≤ L.graph.outDegree L.source) (c : r ≤ L.graph.inDegree L.sink)
    (h : ∀ j, 0 < j → 3 * (j-1) + 2*r ≤ 2*m → AllFound keep m j r) :
    ∃ B, keep B ∧ ∃ d, R.Projection B d := by
  haveI := L.graph.vertices
  obtain ⟨j,g⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := V)).ne'
  let e := (Fintype.orderIsoFinOfCardEq V g).symm
  have u := L.profile e p s k b c
  have jp : 0 < j := by
    have ne := e.injective.ne L.distinct
    obtain ⟨l,r⟩ := L.position_endpoints e s
    exact Nat.pos_of_ne_zero fun d => ne (Fin.ext (l.trans (r.trans d).symm))
  exact L.projection e p s u (h _ jp (u.bound_levels jp))

end Wiring

theorem project_one (p : R.Perfect) (k : R.order = m)
    (h : ∀ j, 0 < j → 3 * (j-1) + 2 ≤ 2*m → AllFound keep m j 1) :
    ∃ B, keep B ∧ ∃ d, R.Projection B d := by
  classical
  letI : Fintype (Set.range R.ordinate) := Fintype.ofFinite _
  exact R.levels.classified p (fun _ _ h => h) k (R.levels.pos_out R.levels.distinct)
    (R.levels.pos_in R.levels.distinct.symm) h

end Squared
end

end Xu.Tiling
