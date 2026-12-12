import XuGraph.Chapter03.SpaceDrawing
import Mathlib.Algebra.Polynomial.Roots

namespace Xu.UGraph
open Set unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E}

structure Trace (G : UGraph V E) extends G.Drawing where
  avoids : ∀ e t, t ∈ Ioo (0 : I) 1 → ∀ v, curve e t ≠ point v
  inj : ∀ e t, t ∈ Ioo (0 : I) 1 → ∀ u, curve e t = curve e u → t = u

namespace Trace
variable (T : G.Trace)

def meets (e f : E) (z : Plane) := z ∈ T.curve e '' Ioo (0 : I) 1 ∧ z ∈ T.curve f '' Ioo (0 : I) 1

def Covered (C : Finset (Sym2 E × Plane)) :=
  ∀ e f, e ≠ f → ∀ z, T.meets e f z → (s(e,f),z) ∈ C

theorem uncrossed {F : Type*} (j : F ↪ E)
    (a : ∀ e f, e ≠ f → ∀ z, ¬T.meets (j e) (j f) z) :
    (UGraph.mk G.vertices (fun e => G.ends (j e))).Planar := by
  let R : (UGraph.mk G.vertices (fun e => G.ends (j e))).Representation Plane := {
    point := T.point
    first := T.first ∘ j
    last := T.last ∘ j
    endpoints := fun e => T.endpoints (j e)
    curve := fun e => T.curve (j e)
    avoids := fun e => T.avoids (j e)
    unique := by
      intro e t h f u eq
      by_cases d : e = f
      · subst f;exact ⟨rfl,T.inj _ _ h _ eq⟩
      have m : u ∈ Ioo (0 : I) 1 := by
        rcases Representation.split_time u with rfl|rfl|k
        · exact (T.avoids _ _ h _ (eq.trans (T.curve (j f)).source)).elim
        · exact (T.avoids _ _ h _ (eq.trans (T.curve (j f)).target)).elim
        exact k
      exact False.elim (a e f d _ ⟨⟨t,h,eq⟩,u,m,rfl⟩)
  }
  let x := Complex.equivRealProdCLM.symm
  exact ⟨R.map x x.continuous.continuousOn x.injective.injOn⟩

open Space Polynomial

def coord (a b k t : ℝ) := a+(b-a)*t+t*(1-t)*(t+k)

def lift (a b k : ℝ) : Path ((a,0) : Plane) (b,0) where
  toFun t := (coord a b k t,height t)
  continuous_toFun := by unfold coord height;fun_prop
  source' := by simp [coord,height]
  target' := by simp [coord,height]

theorem lift_same (a b k : ℝ) (ab : a ≤ b) (t : I) (h : t ∈ Ioo (0 : I) 1)
    (u : I) (e : lift a b k t = lift a b k u) : t = u := by
  have p : height t = height u := congrArg Prod.snd e
  have r : a+(b-a)*(t : ℝ)+height t*((t : ℝ)+k) =
      a+(b-a)*(u : ℝ)+height u*((u : ℝ)+k) := congrArg Prod.fst e
  rw [← p] at r
  have q : ((t : ℝ)-(u : ℝ))*(b-a+height t) = 0 := by linarith
  have v := high h
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (by linarith)))

def poly (a b k : ℝ) (x : ℝ[X]) :=
  C a + (C b-C a)*x + x*(1-x)*(x+C k)

theorem eval_poly (a b k t : ℝ) (x : ℝ[X]) :
    (poly a b k x).eval t = coord a b k (x.eval t) := by simp [poly,coord]

theorem poly_ne {a b c d k l : ℝ} (n : k ≠ l) {x : ℝ[X]}
    (h : x = X ∨ x = 1-X) : poly a b k X - poly c d l x ≠ 0 := by
  intro eq
  have f (t : ℝ) := congrArg (eval t) (sub_eq_zero.mp eq)
  rcases h with rfl|rfl <;>
    have h0 := f 0 <;> have h1 := f 1 <;> have h2 := f (1/2) <;>
    simp only [eval_poly,eval_X,eval_sub,eval_one,coord] at h0 h1 h2 <;>
    apply n <;> linarith

theorem lifted_finite {a b c d k l : ℝ} (n : k ≠ l) :
    (range (lift a b k) ∩ range (lift c d l)).Finite := by
  let points (t : ℝ) : Plane := (coord a b k t,t*(1-t))
  apply (((finite_setOf_isRoot (poly_ne (a := a) (b := b) (c := c) (d := d)
    n (x := X) (.inl rfl))).union (finite_setOf_isRoot (poly_ne (a := a) (b := b) (c := c)
      (d := d) n (x := 1-X) (.inr rfl)))).image points).subset
  rintro _ ⟨⟨t,rfl⟩,u,e⟩
  have q : coord c d l u = coord a b k t := congrArg Prod.fst e
  have w : (u : ℝ)*(1-u.val) = (t : ℝ)*(1-t.val) := congrArg Prod.snd e
  have z : ((t : ℝ)-(u : ℝ)) * (1-(t : ℝ)-(u : ℝ)) = 0 := by linarith
  refine ⟨t,?_,rfl⟩
  rcases mul_eq_zero.mp z with m|m
  · left
    simp only [mem_setOf_eq,IsRoot,eval_sub,eval_poly,eval_X,sub_eq_zero]
    exact q.symm.trans (congrArg (coord c d l) (sub_eq_zero.mp m).symm)
  right
  simp only [mem_setOf_eq,IsRoot,eval_sub,eval_poly,eval_X,eval_one,sub_eq_zero]
  exact q.symm.trans (congrArg (coord c d l) (by linarith))

variable [Fintype V] [Fintype E]

def standard (G : UGraph V E) : G.Trace := by
  have ends (e : E) : ∃ x y, s(x,y) = G.ends e ∧ index x ≤ index y := by
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    rcases le_total (index x) (index y) with l|l
    · exact ⟨x,y,h,l⟩
    exact ⟨y,x,(Sym2.eq_swap ..).trans h,l⟩
  choose f l a b using ends
  exact {
    point := ⟨fun x => (index x,0),fun _ _ eq => index.injective (congrArg Prod.fst eq)⟩
    first := f
    last := l
    endpoints := a
    curve := fun e => lift _ _ (index e)
    avoids := fun _ _ u _ eq => (high u).ne' (congrArg Prod.snd eq)
    inj := fun e => lift_same _ _ (index e) (b e)
  }

theorem standard_finite (G : UGraph V E) (e f : E) (n : e ≠ f) :
    (range ((standard G).curve e) ∩ range ((standard G).curve f)).Finite :=
  lifted_finite (index.injective.ne n)

end Trace

def CrossingsAtMost (G : UGraph V E) (k : ℕ) :=
  ∃ (T : G.Trace) (C : Finset (Sym2 E × Plane)), T.Covered C ∧ C.card ≤ k

variable [Fintype V] [Fintype E]

theorem crossing_exists (G : UGraph V E) : ∃ k, G.CrossingsAtMost k := by
  let T := Trace.standard G
  let S (e f : E) := (fun z => (s(e,f),z)) '' (range (T.curve e) ∩ range (T.curve f))
  have h : (⋃ e, ⋃ f ∈ ({e}ᶜ : Set E), S e f).Finite :=
    finite_iUnion fun e => (Set.toFinite _).biUnion fun f n =>
      (Trace.standard_finite G e f (Ne.symm n)).image _
  refine ⟨_,T,h.toFinset,?_,le_rfl⟩
  rintro e f n z ⟨⟨t,_,a⟩,⟨u,_,b⟩⟩
  exact h.mem_toFinset.mpr (mem_iUnion.mpr ⟨e,mem_iUnion₂.mpr
    ⟨f,n.symm,z,⟨⟨t,a⟩,u,b⟩,rfl⟩⟩)

open scoped Classical in
def crossingNumber (G : UGraph V E) := Nat.find (crossing_exists G)

theorem crossing_minimum (G : UGraph V E) : G.CrossingsAtMost G.crossingNumber := by
  classical
  exact Nat.find_spec (crossing_exists G)

theorem CrossingsAtMost.le {k : ℕ} (h : G.CrossingsAtMost k) : G.crossingNumber ≤ k := by
  classical
  exact Nat.find_min' (crossing_exists G) h

theorem crossing_zero (G : UGraph V E) : G.crossingNumber = 0 ↔ G.Planar := by
  constructor
  · intro k
    obtain ⟨T,C,h,m⟩ := G.crossing_minimum
    have e : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst C
    exact T.uncrossed (Function.Embedding.refl E) fun e f n z b =>
      Finset.notMem_empty _ (h e f n z b)
  rintro ⟨R⟩
  let f := Complex.equivRealProdCLM
  let P := R.map f f.continuous.continuousOn f.injective.injOn
  let T : G.Trace := {
    toDrawing := ⟨P.point,P.first,P.last,P.endpoints,P.curve⟩
    avoids := P.avoids
    inj := fun e t h u r => (P.unique e t h e u r).2
  }
  apply Nat.eq_zero_of_le_zero
  apply CrossingsAtMost.le
  refine ⟨T,∅,?_,le_rfl⟩
  rintro e a n z ⟨⟨t,m,p⟩,u,_,q⟩
  exact False.elim (n (P.unique e t m a u (p.trans q.symm)).1)

end
end Xu.UGraph
