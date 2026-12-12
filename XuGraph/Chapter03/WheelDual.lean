import XuGraph.Chapter03.Wheels

namespace Xu.UGraph
open Finset

theorem Representation.peripheral_table {V E ι : Type*} {G : UGraph V E}
    [Fintype V] [Fintype E] [Fintype ι] (R : G.PlaneGraph)
    (C : ι → Finset E) (p : ∀ i, G.Peripheral (C i)) (d : Function.Injective C)
    (m : Fintype.card ι = R.faceCount) :
    ∃ f : ι ≃ R.Face, ∀ i e, e ∈ R.boundary (f i) ↔ e ∈ C i := by
  choose f h _ using fun i => R.peripheral_face (p i)
  have b : Function.Injective f := by
    intro i j e
    apply d
    ext k
    rw [← h,← h,e]
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨b,m.trans Nat.card_eq_fintype_card⟩),h⟩

namespace Wheel
variable (n : ℕ)

theorem edge_mem (i : WheelIndex n) (x : Option (WheelIndex n)) :
    edge n i ∈ faces n x ↔ x = none ∨ x = some i := by
  cases x with
  | none => exact iff_of_true (mem_map.mpr ⟨i,mem_univ _,rfl⟩) (.inl rfl)
  | some j => simp [faces,edge,spoke,eq_comm]

theorem spoke_mem (i : WheelIndex n) (x : Option (WheelIndex n)) :
    spoke n i ∈ faces n x ↔ ∃ j, x = some j ∧ (i = j+1 ∨ i = j) := by
  cases x with
  | none =>
    refine iff_of_false ?_ (by simp)
    intro m
    obtain ⟨_,_,k⟩ := mem_map.mp m
    exact Sum.inl_ne_inr k
  | some j => simp [faces,edge,spoke]

theorem distinct : Function.Injective (faces n) := by
  rintro (_|i) (_|j) h
  · rfl
  · have t := (spoke_mem n j (some j)).mpr ⟨j,rfl,.inr rfl⟩
    rw [← h,spoke_mem] at t
    simp at t
  · have t := (spoke_mem n i (some i)).mpr ⟨i,rfl,.inr rfl⟩
    rw [h,spoke_mem] at t
    simp at t
  have t := (edge_mem n i (some i)).mpr (.inr rfl)
  rw [h,edge_mem] at t
  exact (t.resolve_left (by simp)).symm

def switch : WheelIndex n ⊕ WheelIndex n ≃ WheelIndex n ⊕ WheelIndex n where
  toFun := Sum.elim (fun i => spoke n (i+1)) (edge n)
  invFun := Sum.elim (spoke n) (fun i => edge n (i-1))
  left_inv := by rintro (i|i) <;> simp [edge,spoke]
  right_inv := by rintro (i|i) <;> simp [edge,spoke]

theorem face_count (R : (wheel n).PlaneGraph) : R.faceCount = n+4 := by
  have m := R.euler (apex_connected _)
  rw [order,size] at m
  omega

theorem self_dual (R : (wheel n).PlaneGraph) : R.SelfDual := by
  obtain ⟨f,b⟩ := R.peripheral_table (faces n) (peripheral n) (distinct n)
    ((order n).trans (face_count n R).symm)
  have a (x : Option (WheelIndex n)) (i) : R.dual.Inc i (f x) ↔ i ∈ faces n x :=
    (R.dual_inc _ _).trans (b x i)
  refine ⟨⟨f,switch n,?_⟩⟩
  rintro (i|i)
  · change R.dual.ends (spoke n (i+1)) = s(f (some i),f (some (i+1)))
    apply (Sym2.mem_and_mem_iff
      (f.injective.ne (fun w => next_ne n i (Option.some.inj w).symm))).mp
    exact ⟨(a _ _).mpr ((spoke_mem _ _ _).mpr ⟨i,rfl,.inl rfl⟩),
      (a _ _).mpr ((spoke_mem _ _ _).mpr ⟨_,rfl,.inr rfl⟩)⟩
  change R.dual.ends (edge n i) = s(f none,f (some i))
  exact (Sym2.mem_and_mem_iff (f.injective.ne (by simp))).mp
    ⟨(a _ _).mpr ((edge_mem _ _ _).mpr (.inl rfl)),
      (a _ _).mpr ((edge_mem _ _ _).mpr (.inr rfl))⟩

theorem self_dual_of_order (m : ℕ) (h : 4 ≤ m) :
    ∃ n : ℕ, (wheel n).order = m ∧ ∃ R : (wheel n).PlaneGraph, R.SelfDual :=
  ⟨m-4,by rw [order];omega,(planar _).some,self_dual _ _⟩

end Wheel
end Xu.UGraph
