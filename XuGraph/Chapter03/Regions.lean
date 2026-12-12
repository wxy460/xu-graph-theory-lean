import XuGraph.Chapter03.Stereographic
import Mathlib.Topology.Connected.LocallyConnected

namespace Xu
open Set Metric Bornology
noncomputable section

@[ext] structure Region (K : Set ℂ) where
  points : Set ℂ
  component : ∃ x ∈ Kᶜ, points = connectedComponentIn Kᶜ x

namespace Region
variable {K : Set ℂ} (U W : Region K) {x : ℂ}

def atPoint {x : ℂ} (p : x ∉ K) : Region K :=
  ⟨connectedComponentIn Kᶜ x,x,p,rfl⟩

theorem contains {x : ℂ} (p : x ∉ K) : x ∈ (atPoint p).points :=
  mem_connectedComponentIn p

theorem connected : IsConnected U.points := by
  obtain ⟨x,h,e⟩ := U.component
  rw [e]; exact isConnected_connectedComponentIn_iff.mpr h

def anchor := U.connected.nonempty.choose

theorem anchor_mem : U.anchor ∈ U.points := U.connected.nonempty.choose_spec

theorem outside : U.points ⊆ Kᶜ := by
  obtain ⟨x,_,e⟩ := U.component
  rw [e];exact connectedComponentIn_subset _ _

theorem anchor_out : U.anchor ∉ K := U.outside U.anchor_mem

theorem at_mem (m : x ∈ U.points) : U.points = connectedComponentIn Kᶜ x := by
  obtain ⟨p,_,e⟩ := U.component
  rw [e] at m ⊢
  exact connectedComponentIn_eq m

theorem eq_of_mem (u : x ∈ U.points) (w : x ∈ W.points) : U = W :=
  Region.ext ((U.at_mem u).trans (W.at_mem w).symm)

theorem maximal {S : Set ℂ} (c : IsPreconnected S) (s : S ⊆ Kᶜ) (xS : x ∈ S)
    (m : x ∈ U.points) : S ⊆ U.points := by
  rw [U.at_mem m]
  exact c.subset_connectedComponentIn xS s

theorem isOpen (k : IsClosed K) : IsOpen U.points := by
  rw [U.at_mem U.anchor_mem]
  exact k.isOpen_compl.connectedComponentIn

theorem closure_out (k : IsClosed K) (h : x ∈ closure U.points) (n : x ∉ K) : x ∈ U.points := by
  let T := atPoint n
  obtain ⟨z,s,t⟩ := (_root_.mem_closure_iff.mp h) T.points (T.isOpen k) (contains n)
  have e := U.eq_of_mem T t s
  rw [e];exact contains n

theorem border (k : IsClosed K) : frontier U.points ⊆ K := by
  rw [frontier,(U.isOpen k).interior_eq]
  exact fun x h => by_contra fun n => h.2 (U.closure_out k h.1 n)

theorem far (n : ¬ IsBounded U.points) (r : ℝ) : ∃ x ∈ U.points, r < ‖x‖ := by
  by_contra! h
  exact n (isBounded_closedBall.subset (show U.points ⊆ closedBall (0 : ℂ) r from
    fun x m => by simpa [mem_closedBall] using h x m))

theorem outside_circle (k : K ⊆ ball 0 (‖x‖ : ℝ)) : sphere 0 ‖x‖ ⊆ Kᶜ := by
  intro y a m
  exact (mem_sphere.mp a).not_lt (mem_ball.mp (k m))

theorem contains_far (k : K ⊆ ball 0 ‖x‖) (m : ‖U.anchor‖ ≤ ‖x‖) (n : ¬ IsBounded U.points) :
    x ∈ U.points := by
  obtain ⟨z,t,l⟩ := U.far n ‖x‖
  obtain ⟨y,hy,eq⟩ := U.connected.isPreconnected.intermediate_value U.anchor_mem t
    continuous_norm.continuousOn (show ‖x‖ ∈ Icc ‖U.anchor‖ ‖z‖ from ⟨m,l.le⟩)
  have c := isPreconnected_sphere (E := ℂ)
    (Module.one_lt_rank_of_one_lt_finrank (by rw [plane_rank];decide)) 0 ‖x‖
  exact U.maximal c (outside_circle k) (by simpa [mem_sphere] using eq) hy
    (by simp)

theorem unique_exterior (k : IsCompact K) (u : ¬ IsBounded U.points) (w : ¬ IsBounded W.points) :
    U = W := by
  obtain ⟨r,h⟩ := k.isBounded.subset_ball 0
  obtain ⟨x,a,b⟩ := U.far u (max r ‖W.anchor‖)
  exact U.eq_of_mem W a (W.contains_far (h.trans (ball_subset_ball ((le_max_left _ _).trans b.le)))
    ((le_max_right _ _).trans b.le) w)

theorem exterior_exists (k : IsCompact K) : ∃! U : Region K, ¬ IsBounded U.points := by
  obtain ⟨r,h⟩ := k.isBounded.subset_ball 0
  let a := max r 1
  let S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ici a
  have c : IsPreconnected S := isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
  have n : S ⊆ Kᶜ := by
    rintro _ ⟨t,mt,rfl⟩ p
    have b := mem_ball.mp (h p)
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at b
    exact b.not_ge ((le_max_left r 1).trans ((show a ≤ t from mt).trans (le_abs_self _)))
  have m : (a : ℂ) ∈ S := ⟨a,mem_Ici.mpr le_rfl,rfl⟩
  let U := atPoint (n m)
  have ub : ¬ IsBounded U.points := by
    intro bounded
    obtain ⟨l,p⟩ := bounded.subset_ball 0
    have b := mem_ball.mp (p (U.maximal c n m (contains (n m))
      (show ((max a l : ℝ) : ℂ) ∈ S from ⟨_,mem_Ici.mpr (le_max_left _ _),rfl⟩)))
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at b
    exact b.not_ge ((le_max_right a l).trans (le_abs_self _))
  exact ⟨U,ub,fun W w => W.unique_exterior U k w ub⟩

end Region

namespace UGraph
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

abbrev Representation.Face := Region R.carrier

def Representation.faceCount := Nat.card R.Face

def Representation.boundary (U : R.Face) : Set E :=
  {e | ∃ t ∈ Ioo (0 : unitInterval) 1, R.curve e t ∈ frontier U.points}

def Representation.InteriorFace (U : R.Face) := IsBounded U.points

def Representation.ExteriorFace (U : R.Face) := ¬ R.InteriorFace U

theorem Representation.exterior_unique [Finite V] [Finite E] : ∃! U : R.Face, R.ExteriorFace U :=
  Region.exterior_exists R.compact

end UGraph
end
end Xu
