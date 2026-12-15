import XuGraph.Chapter01.MooreFiveSteps

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V] {f : V → Bool} {t : Bool} {k : ℕ}

theorem Halves.kept (s : Halves G f) (p : Pentagon G) (h : ∀ i, f (p.atV i) = t)
    (m : p.Has x) (a : G.Adj x y) (n : f y = t) : p.Has y := by
  obtain ⟨i,rfl⟩ := m
  have u : p.atV (i+1) ∈ inside G f (p.atV i) :=
    in_inside.mpr ⟨p.step i,(h _).trans (h i).symm⟩
  have v : p.atV (i+4) ∈ inside G f (p.atV i) :=
    in_inside.mpr ⟨p.join ((by decide : ∀ j : F, Rim j (j+4)) i),(h _).trans (h i).symm⟩
  have diff := (p.inj s.toLocal).ne ((by decide : ∀ j : F, j+1 ≠ j+4) i)
  rcases s.either u v diff (in_inside.mpr ⟨a,n.trans (h i).symm⟩) with rfl|rfl
  · exact p.contains _
  exact p.contains _

theorem Halves.meet (s : Halves G f) (p q : Pentagon G)
    (h : ∀ i, f (p.atV i) = t) (g : ∀ i, f (q.atV i) = t)
    (m : p.Has x) (n : q.Has x) (a : q.Has y) : p.Has y := by
  obtain ⟨i,rfl⟩ := n
  obtain ⟨j,rfl⟩ := a
  have next (l : F) (r : p.Has (q.atV l)) := s.kept p h r (q.step l) (g _)
  have m₁ := next i m
  have m₂ := next _ m₁
  have m₃ := next _ m₂
  have m₄ := next _ m₃
  have c : ∀ i j : F, j=i ∨ j=i+1 ∨ j=i+1+1 ∨ j=i+1+1+1 ∨ j=i+1+1+1+1 := by decide
  rcases c i j with rfl|rfl|rfl|rfl|rfl <;> assumption

structure Slice (G : UGraph V E) (f : V → Bool) (t : Bool) (k : ℕ) where
  p : Fin k → Pentagon G
  fixed : ∀ i j, f ((p i).atV j) = t
  disjoint : ∀ ⦃i j x⦄, (p i).Has x → (p j).Has x → i = j

theorem slice_exists (r : Rules G d) (s : Halves G f) (hd : d = 3 ∨ d = 7) (u : Bool) :
    Nonempty (Slice G f u (d-2)) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(side f (!u)) by
    rw [count_side r s hd];omega)
  have fx := in_side.mp hx
  let D := (near G x).filter fun y => f y ≠ f x
  let e : Fin (d-2) ≃ ↥D :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe D).trans (other_side r s x))).symm
  have m (i) : G.Adj x (e i).val ∧ f (e i).val = u := by
    have a := mem_filter.mp (e i).property
    refine ⟨mem_near.mp a.1,?_⟩
    cases u <;> simp [fx] at a <;> exact a.2
  choose p a b using fun i => s.through (e i).val
  have fixed (i j) := (b i j).trans (m i).2
  refine ⟨⟨p,fixed,?_⟩⟩
  intro i j v l w
  have q := s.meet _ _ (fixed i) (fixed j) l w (a j)
  have o : ¬(p i).Has x := by
    rintro ⟨k,rfl⟩
    have e := fx.symm.trans (fixed i k)
    cases u <;> contradiction
  obtain ⟨v,hv⟩ := a i
  obtain ⟨w,hw⟩ := q
  have ne := (p i).one_neighbor r.toLocal o (show G.Adj x ((p i).atV v) by rw [hv]; exact (m i).1)
    (show G.Adj x ((p i).atV w) by rw [hw];exact (m j).1)
  exact e.injective (Subtype.ext (hv.symm.trans ((congrArg _ ne).trans hw)))

namespace Slice

variable (C : Slice G f t k) (s : Halves G f)

def point (i : Fin k) (x : F) := (C.p i).atV x

omit [Fintype V] in
theorem color (i x) : f (C.point i x) = t := C.fixed i x

omit [Fintype V] in
theorem inj (h : Local G) :
    Function.Injective (fun q : Fin k × F => C.point q.1 q.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have ij : i = j := C.disjoint ⟨x,e⟩ ((C.p j).contains y)
  subst j
  exact Prod.ext rfl ((C.p i).inj h e)

theorem adjacent (i j : Fin k) (x y : F) (s : Halves G f) :
    G.Adj (C.point i x) (C.point j y) ↔ i = j ∧ Rim x y := by
  constructor
  · intro e
    have h := s.kept _ (C.fixed i) ((C.p i).contains x) e (C.fixed _ _)
    have a : i = j := C.disjoint h ((C.p j).contains _)
    subst j
    exact ⟨rfl,((C.p i).induced s.toLocal x y).mp e⟩
  rintro ⟨rfl,b⟩
  exact (C.p i).join b

theorem covers (r : Rules G d) (s : Halves G f) (hd : d = 3 ∨ d = 7)
    (C : Slice G f t (d-2)) (x : V) (m : f x = t) :
    ∃ q : Fin (d-2) × F, C.point q.1 q.2 = x := by
  let A (q : Fin (d-2) × F) := C.point q.1 q.2
  have eq : univ.image A = side f t := by
    refine eq_of_subset_of_card_le ?_ ?_
    · rintro _ h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact in_side.mpr (C.fixed _ _)
    rw [card_image_of_injective _ (C.inj r.toLocal),card_univ,count_side r s hd]
    simp [F]
  have h := in_side.mpr m
  rw [← eq,mem_image] at h
  exact ⟨h.choose,h.choose_spec.2⟩

end Slice

end MooreUnique

end
end Xu
