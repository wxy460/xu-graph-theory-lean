import XuGraph.Chapter03.Straight
import XuGraph.Chapter03.TreeFaces

namespace Xu
open Set unitInterval
noncomputable section
abbrev Space := ℝ × ℝ × ℝ

namespace Space
variable {V E : Type*}
def index [Fintype V] : V ↪ ℝ where
  toFun x := ((Fintype.equivFin V x).val : ℝ)
  inj' _ _ h := (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective h))

def height (t : I) : ℝ := (t : ℝ)*(1-(t : ℝ))
def along (a b : ℝ) (t : I) : ℝ := a + (t : ℝ) * (if a = b then height t else b-a)

theorem high {t : I} (u : t ∈ Ioo (0 : I) 1) : 0 < height t :=
  mul_pos u.1 (sub_pos.mpr u.2)

theorem along_inj {a b : ℝ} {t u : I} (m : t ∈ Ioo (0 : I) 1)
    (h : height t = height u) (eq : along a b t = along a b u) : t = u := by
  unfold along at eq
  rw [← h] at eq
  refine Subtype.ext (mul_right_cancel₀ ?_ (add_left_cancel eq))
  split
  · exact (high m).ne'
  next v => exact sub_ne_zero.mpr (Ne.symm v)

theorem height_cont : Continuous height := by unfold height;fun_prop
theorem along_cont (a b : ℝ) : Continuous (along a b) := by
  unfold along
  by_cases n : a = b <;> simp only [n,↓reduceIte,height] <;> fun_prop

def arc (a b k : ℝ) : Path ((a,(0,0)) : Space) (b,(0,0)) where
  toFun t := (along a b t,height t,height t * k)
  continuous_toFun := (along_cont a b).prodMk (height_cont.prodMk (height_cont.mul continuous_const))
  source' := by simp [along,height]
  target' := by by_cases h : a = b <;> simp [along,height,h]

def flat (a b : ℝ) : Path ((a,0) : Plane) (b,0) where
  toFun t := (along a b t,height t)
  continuous_toFun := (along_cont a b).prodMk height_cont
  source' := by simp [along,height]
  target' := by by_cases h : a = b <;> simp [along,height,h]

variable [Fintype V] (G : UGraph V E)

def embedding [Fintype E] : G.Representation Space where
  point := ⟨fun x => (index x,0,0),fun _ _ eq => index.injective (congrArg Prod.fst eq)⟩
  first e := (G.ends e).out.1
  last e := (G.ends e).out.2
  endpoints e := (G.ends e).out_eq
  curve e := arc _ _ (index e)
  avoids _ _ u _ eq := (high u).ne' (congrArg (fun z : Space => z.2.1) eq)
  unique e t h a u eq := by
    have l : height t = height u := congrArg (fun z : Space => z.2.1) eq
    have r : height t * index e = height u * index a := congrArg (fun z : Space => z.2.2) eq
    rw [← l] at r
    obtain rfl : e = a := index.injective (mul_left_cancel₀ (high h).ne' r)
    exact ⟨rfl,along_inj (a := index (G.ends e).out.1) (b := index (G.ends e).out.2)
      h l (congrArg Prod.fst eq)⟩

def single [Subsingleton E] : G.Representation Plane where
  point := ⟨fun x => (index x,0),fun _ _ eq => index.injective (congrArg Prod.fst eq)⟩
  first e := (G.ends e).out.1
  last e := (G.ends e).out.2
  endpoints e := (G.ends e).out_eq
  curve _ := flat _ _
  avoids _ _ u _ eq := (high u).ne' (congrArg Prod.snd eq)
  unique e t h a u eq := by
    obtain rfl := Subsingleton.elim e a
    exact ⟨rfl,along_inj (a := index (G.ends e).out.1) (b := index (G.ends e).out.2)
      h (congrArg Prod.snd eq) (congrArg Prod.fst eq)⟩

theorem planar_single [Subsingleton E] : G.Planar :=
  let f := Complex.equivRealProdCLM.symm
  ⟨(single G).map f f.continuous.continuousOn f.injective.injOn⟩

theorem embeds [Fintype E] : G.Embeds Space := ⟨embedding G⟩
theorem directed [Fintype E] (D : DGraph V E) : D.Embeds Space := embeds D.underlying

end Space
end
end Xu
