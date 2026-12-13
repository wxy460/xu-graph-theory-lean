import FourColor.RealPlane
import XuGraph.Chapter06.Tait

namespace Xu.UGraph.MapFour
open Set Metric
open FourColor.RealPlane
noncomputable section

def xy : Point ≃ ℂ where
  toFun z := ⟨z.x,z.y⟩
  invFun w := ⟨w.re,w.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

def liftSet (U : Set ℂ) : FourColor.RealPlane.Region := fun a => xy a ∈ U

def lower (u : FourColor.RealPlane.Region) : Set ℂ := {z | u (xy.symm z)}

theorem lower_open {u : FourColor.RealPlane.Region} (h : Open u) : IsOpen (lower u) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨r,hr,j⟩ := h _ hz
  let S := Complex.re ⁻¹' Ioo r.hspan.lo r.hspan.hi ∩ Complex.im ⁻¹' Ioo r.vspan.lo r.vspan.hi
  exact ⟨S,fun w hw => j _ hw,(isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im),hr⟩

theorem lift_open {U : Set ℂ} (h : IsOpen U) : Open (liftSet U) := by
  intro z hz
  obtain ⟨d,p,b⟩ := Metric.isOpen_iff.mp h (xy z) hz
  refine ⟨⟨⟨z.x-d/2,z.x+d/2⟩,⟨z.y-d/2,z.y+d/2⟩⟩,?_,?_⟩
  · simp only [inRectangle,inInterval]
    constructor <;> constructor <;> linarith
  rintro w ⟨⟨a,c⟩,r,t⟩
  apply b
  rw [mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  change |w.x-z.x| + |w.y-z.y| < d
  change z.x-d/2 < w.x at a
  change w.x < z.x+d/2 at c
  change z.y-d/2 < w.y at r
  change w.y < z.y+d/2 at t
  have f : |w.x-z.x| < d/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have g : |w.y-z.y| < d/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  linarith

theorem lift_closure (U : Set ℂ) (a : Point) :
    FourColor.RealPlane.closure (liftSet U) a ↔ xy a ∈ _root_.closure U := by
  rw [_root_.mem_closure_iff]
  constructor
  · intro h W w m
    obtain ⟨z,i,j⟩ := h _ (lift_open w) m
    exact ⟨xy z,j,i⟩
  intro h w o m
  obtain ⟨z,i,j⟩ := h (lower w) (lower_open o) m
  exact ⟨xy.symm z,j,i⟩

theorem lift_connected {U : Set ℂ} (h : IsPreconnected U) :
    FourColor.RealPlane.Connected (liftSet U) := by
  rintro u v a b c ⟨x,s,t⟩ ⟨y,i,j⟩
  obtain ⟨z,_,p,q⟩ := h (lower u) (lower v) (lower_open a) (lower_open b)
    (fun w r => c (xy.symm w) r) ⟨xy x,t,s⟩ ⟨xy y,j,i⟩
  exact ⟨xy.symm z,p,q⟩

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def regions : FourColor.RealPlane.Map := fun a b =>
  ∃ U : R.Face, xy a ∈ U.points ∧ xy b ∈ U.points

def inside (U : R.Face) := xy.symm U.anchor

theorem region_eq {a : Point} {U : R.Face} (i : xy a ∈ U.points) :
    regions R a = liftSet U.points := by
  funext b
  apply propext
  constructor
  · rintro ⟨W,m,n⟩
    rwa [U.eq_of_mem W i m]
  exact fun h => ⟨U,i,h⟩

theorem inside_eq (U : R.Face) : regions R (inside R U) = liftSet U.points :=
  region_eq R U.anchor_mem

theorem simple [Finite V] [Finite E] : SimpleMap (regions R) := by
  constructor
  · constructor
    · rintro _ _ ⟨U,m,n⟩
      exact ⟨U,n,m⟩
    rintro _ _ ⟨U,i,j⟩ _ ⟨W,m,n⟩
    exact ⟨U,i,(U.eq_of_mem W j m).symm ▸ n⟩
  · rintro a b ⟨U,i,j⟩
    rw [region_eq R i]
    exact lift_open (U.isOpen R.compact.isClosed) b j
  rintro a u v i j h ⟨b,s,U,l,r⟩ t
  rw [region_eq R l] at h t
  exact lift_connected U.connected.isPreconnected u v i j h ⟨b,s,r⟩ t

end
end Xu.UGraph.MapFour
