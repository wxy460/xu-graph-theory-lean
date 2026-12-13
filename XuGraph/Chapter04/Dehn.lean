import XuGraph.Chapter04.SquaredRectangle
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Rat

namespace Xu.Tiling
noncomputable section
open Finset
variable {E : Type*} {t : E → Tile} {S : Finset E} {l r a b : ℝ}

theorem Cover.dehn (h : Cover t S l r a b) (f g : ℝ →ₗ[ℚ] ℝ) :
    ∑ i ∈ S, f (t i).side * g (t i).side = f (r - l) * g (b - a) := by
  have row (y : ℝ) : ∑ i ∈ S, f (t i).side * band (t i).top (t i).bottom y =
      f (r-l) * band a b y := by
    have s := integrate_bands (S := S) (l := fun i => (t i).left)
      (r := fun i => (t i).right) (w := fun i => (t i).Y y) (h.transpose y) f
    simpa only [← map_sub,Tile.right,add_sub_cancel_left,Tile.Y,mul_comm] using s
  simpa only [← map_sub,Tile.bottom,add_sub_cancel_left] using integrate_bands row g

theorem Cover.commute (h : Cover t S l r a b) (f : ℝ →ₗ[ℚ] ℝ) :
    (r-l) * f (b-a) = f (r-l) * (b-a) := by
  have c := h.dehn LinearMap.id f
  have d := h.dehn f LinearMap.id
  simp only [LinearMap.id_apply] at c d
  rw [← c,← d]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem ratio_of_annihilators {u v : ℝ} (pos : 0 < v)
    (h : ∀ f : ℝ →ₗ[ℚ] ℝ, f v = 0 → f u = 0) :
    ∃ q : ℚ, u / v = (q : ℝ) := by
  let W := Submodule.span ℚ ({v} : Set ℝ)
  have mem : u ∈ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W u).mp
    intro f k
    have fv := (Submodule.mem_dualAnnihilator f).mp k v (Submodule.subset_span (Set.mem_singleton v))
    have z := h ((Algebra.linearMap ℚ ℝ).comp f) (by rw [LinearMap.comp_apply,fv,map_zero])
    change (f u : ℝ) = 0 at z
    exact_mod_cast z
  obtain ⟨q,r⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨q,(div_eq_iff pos.ne').mpr (by rwa [eq_comm,← Rat.smul_def])⟩

theorem Tiles.rational (h : Tiles t S l r a b) : ∃ q : ℚ, (r-l) / (b-a) = (q : ℝ) := by
  apply ratio_of_annihilators (sub_pos.mpr h.tall)
  intro f z
  have c := h.cover.commute f
  rw [z,mul_zero,eq_comm,mul_eq_zero] at c
  exact c.resolve_right (sub_pos.mpr h.tall).ne'

theorem Tiles.piece_ratio (h : Tiles t S l r a b) {i : E} (m : i ∈ S) :
    ∃ q : ℚ, (t i).side / (b-a) = (q : ℝ) := by
  apply ratio_of_annihilators (sub_pos.mpr h.tall)
  intro f z
  have c := h.cover.dehn f f
  rw [z,mul_zero] at c
  have g := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (f (t j).side))).mp c i m
  exact mul_self_eq_zero.mp g

namespace Squared
variable [Fintype E] (R : Squared E)

theorem dehn : ∃ q : ℚ, R.width / R.height = (q : ℝ) := by
  simpa using R.tiling.rational

theorem rational_sides (i : E) : ∃ q : ℚ, (R.tile i).side / R.height = (q : ℝ) := by
  simpa using R.tiling.piece_ratio (mem_univ i)

end Squared
end
end Xu.Tiling
