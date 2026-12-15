import XuGraph.Chapter01.MooreSlices

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V] {f : V → Bool} {k : ℕ}

theorem Slice.hit (r : Rules G d) (s : Halves G f) (hd : d = 3 ∨ d = 7)
    (C : Slice G f true (d-2)) (x : V) (m : f x = false) (i : Fin (d-2)) :
    ∃ j, G.Adj x (C.point i j) := by
  let D := (near G x).filter fun y => f y ≠ f x
  have fix (y : D) : G.Adj x y.val ∧ f y.val = true := by
    have a := mem_filter.mp y.property
    exact ⟨mem_near.mp a.1,by simpa [m] using a.2⟩
  choose q h using fun y : D => C.covers r s hd y.val (fix y).2
  have link (a : D) : G.Adj x (C.point (q a).1 (q a).2) := (h a).symm ▸ (fix a).1
  have bij : Function.Bijective (fun a => (q a).1) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_coe];exact other_side r s x⟩
    intro a b e
    change (q a).1 = (q b).1 at e
    have n : ¬(C.p (q b).1).Has x := by
      rintro ⟨k,t⟩
      exact Bool.false_ne_true (m.symm.trans ((congrArg f t.symm).trans (C.fixed _ _)))
    have p := link a
    rw [e] at p
    have d := (C.p _).one_neighbor r.toLocal n p (link b)
    apply Subtype.ext
    rw [← h a,← h b,e,d]
  obtain ⟨a,ea⟩ := bij.2 i
  exact ⟨(q a).2,ea ▸ link a⟩

structure Pair (G : UGraph V E) (f : V → Bool) (k : ℕ) where
  halves : Halves G f
  L : Slice G f false k
  R : Slice G f true k
  M : Fin k → Fin k → (F ≃ F)
  join : ∀ i j x y, G.Adj (L.point i x) (R.point j y) ↔ M i j x = y

theorem pair_exists (r : Rules G d) (s : Halves G f) (hd : d = 3 ∨ d = 7) :
    Nonempty (Pair G f (d-2)) := by
  obtain ⟨L⟩ := slice_exists r s hd false
  obtain ⟨R⟩ := slice_exists r s hd true
  choose m e using fun i j x => R.hit r s hd _ (L.fixed i x) j
  have bij (i j) : Function.Bijective (m i j) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro x y eq
    have h := e i j x
    rw [eq] at h
    refine (L.p i).one_neighbor r.toLocal ?_ (G.adj_symm h) (G.adj_symm (e i j y))
    rintro ⟨k,v⟩
    exact Bool.false_ne_true ((L.fixed i k).symm.trans ((congrArg f v).trans (R.fixed _ _)))
  refine ⟨⟨s,L,R,fun i j => Equiv.ofBijective _ (bij i j),?_⟩⟩
  intro i j x y
  change _ ↔ m i j x = y
  refine ⟨fun h => (R.p _).one_neighbor r.toLocal ?_ (e i j x) h,?_⟩
  · rintro ⟨k,v⟩
    exact Bool.false_ne_true ((L.fixed _ _).symm.trans ((congrArg f v.symm).trans (R.fixed _ _)))
  rintro rfl
  exact e _ _ _

namespace Pair

variable (C : Pair G f k)

theorem link (i j x) : G.Adj (C.L.point i x) (C.R.point j (C.M i j x)) :=
  (C.join _ _ _ _).mpr rfl

theorem diff (i j x y) : C.L.point i x ≠ C.R.point j y := by
  intro e
  exact Bool.false_ne_true ((C.L.fixed _ _).symm.trans ((congrArg f e).trans (C.R.fixed _ _)))

theorem rectangle (i a j b : Fin k) (x y : F) (ia : i ≠ a) (jb : j ≠ b)
    (e : C.M i j x = C.M a j y) : C.M i b x ≠ C.M a b y := by
  intro z
  have n : C.L.point i x ≠ C.L.point a y :=
    fun t => ia (C.L.disjoint ⟨_,t⟩ ((C.L.p a).contains y))
  have c := C.halves.square n ((C.join _ _ _ _).mpr e) (C.link a j y)
    ((C.join _ _ _ _).mpr z) (C.link a b y)
  exact jb (C.R.disjoint ⟨_,c⟩ ((C.R.p b).contains _))

theorem flips (i j : Fin k) (x y : F) (h : Rim x y) : Across (C.M i j x) (C.M i j y) := by
  rw [across_iff]
  have n := (by decide : ∀ x y : F, Rim x y → x ≠ y) x y h
  refine ⟨(C.M i j).injective.ne n,?_⟩
  intro u
  have ll := (C.L.adjacent i i x y C.halves).mpr ⟨rfl,h⟩
  have rr := (C.R.adjacent j j _ _ C.halves).mpr ⟨rfl,u⟩
  exact C.diff _ _ _ _ (C.halves.square (C.diff i j x (C.M i j y)) ll
    (G.adj_symm (C.link i j y)) (C.link i j x) (G.adj_symm rr))

end Pair

end MooreUnique

end
end Xu
