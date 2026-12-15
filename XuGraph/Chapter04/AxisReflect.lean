import XuGraph.Chapter04.AxisBound

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section
namespace Squared
variable {E : Type} [Fintype E] (R : Squared E)

def reflectTile (i : E) : Tile :=
  ⟨(R.tile i).left,R.height - (R.tile i).bottom,(R.tile i).side⟩

theorem bottom_reflect (i : E) :
    (R.reflectTile i).bottom = R.height - (R.tile i).top := by
  simp only [reflectTile,Tile.bottom]
  ring

theorem tiles_reflect : Tiles R.reflectTile univ 0 R.width 0 R.height := by
  refine ⟨R.tiling.wide,R.tiling.tall,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,c,d,e⟩ := R.tiling.fits i hi
    refine ⟨a,b,c,sub_nonneg.mpr e,?_⟩
    rw [bottom_reflect]
    exact sub_le_self _ d
  intro x y
  obtain ⟨t,b,r⟩ := Axis.sample_all (k := 1) (by norm_num) R.height true univ
    (fun i => (R.tile i).top) (fun i => (R.tile i).bottom) 0 R.height y
  simp only [Axis.start,Axis.finish,if_true,one_mul,sub_self,sub_zero] at b r
  rw [b,← R.tiling.cover x t]
  refine sum_congr rfl fun i hi => ?_
  rw [Tile.Y,bottom_reflect]
  exact congrArg ((R.tile i).X x * ·) (r i hi)

def reflect : Squared E := ⟨R.width,R.height,R.reflectTile,R.count,R.tiles_reflect⟩

theorem similar_reflect : R.Similar R.reflect := by
  refine aligned_iff.mpr ⟨1,false,true,Equiv.refl E,.inl ?_⟩
  constructor <;> simp [reflect,reflectTile,Axis.start]

def north := #(univ.filter fun i => (R.tile i).top = 0)
def south := #(univ.filter fun i => (R.tile i).bottom = R.height)
def faces := R.north ≤ R.south

theorem reflect_faces (h : R.south ≤ R.north) : R.reflect.faces := by
  unfold faces north south reflect
  simp only [bottom_reflect]
  have e (x : ℝ) : R.height - x = R.height ↔ x = 0 := by constructor <;> intro <;> linarith
  simp only [reflectTile,sub_eq_zero,e]
  simpa only [north,south,eq_comm] using h

theorem orient_one : ∃ S : Squared E, R.Similar S ∧ S.faces ∧
    (R.swap.faces → S.swap.faces) ∧ S.width = R.width ∧ S.height = R.height := by
  rcases le_total R.north R.south with l|l
  · exact ⟨R,Similar.refl R,l,id,rfl,rfl⟩
  exact ⟨R.reflect,R.similar_reflect,R.reflect_faces l,id,rfl,rfl⟩

theorem orient_both : ∃ S : Squared E, R.Similar S ∧ S.faces ∧ S.swap.faces ∧ S.height ≤ S.width := by
  have w : ∃ T : Squared E, R.Similar T ∧ T.height ≤ T.width := by
    rcases le_total R.height R.width with q|q
    · exact ⟨R,Similar.refl R,q⟩
    refine ⟨R.swap,?_,q⟩
    exact ⟨1,true,false,false,Equiv.refl _,by norm_num,by simp [swap],by simp [swap],
      by simp [Tile.swap,swap]⟩
  obtain ⟨T,v,h⟩ := w
  obtain ⟨P,a,b,_,x,y⟩ := T.orient_one
  obtain ⟨Q,d,e,j,z,t⟩ := P.swap.orient_one
  have eq (U : Squared E) : U.Similar U.swap := by
    refine ⟨1,true,false,false,Equiv.refl _,by norm_num,?_,?_,?_⟩ <;> simp [swap,Tile.swap]
  refine ⟨Q.swap,(v.trans a).trans (((eq P).trans d).trans (eq Q)),j b,?_,?_⟩
  · exact e
  change Q.width ≤ Q.height
  rw [z,t]
  change P.height ≤ P.width
  rwa [x,y]

end Squared
end
end Xu.Tiling
