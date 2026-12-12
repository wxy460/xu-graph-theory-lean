import XuGraph.Chapter03.Polygon
import XuGraph.Chapter03.FacialTriangle
import XuGraph.Chapter03.DualDrawing
import XuGraph.Chapter03.DualDimensions

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E}

def Representation.SelfDual [Finite V] [Finite E] (R : G.PlaneGraph) :=
  G.Isomorphic R.dual

theorem Representation.SelfDual.edges [Fintype V] [Fintype E] {R : G.PlaneGraph}
    (h : R.SelfDual) : G.size + 2 = 2 * G.order := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have n := (iso_counts h).1
  rw [R.dual_order] at n
  have c := (Isomorphic.symm h).some.connected R.dual_connected
  rw [← R.euler c,← n,two_mul]

theorem apex_connected (G : UGraph V E) : G.apex.Connected := by
  have k (x) : G.apex.related.r none x := by
    cases x with
    | none => exact .refl
    | some x => exact Relation.ReflTransGen.single (G.apex_link x)
  exact fun x y => G.apex.related.trans (G.apex.related.symm (k x)) (k y)

variable (n : ℕ)
abbrev WheelIndex (n : ℕ) := Fin (n+3)
def wheel (n : ℕ) := (cycleGraph (n+2)).apex

namespace Wheel

theorem next_ne (i : WheelIndex n) : i + 1 ≠ i := by
  intro h
  have e := congrArg Fin.val h
  rw [Fin.val_add_one] at e
  split at e
  next m => rw [m,Fin.val_last] at e;omega
  omega

theorem two_ne (i : WheelIndex n) : i + 1 + 1 ≠ i := by
  intro h
  have e := congrArg Fin.val h
  rw [Fin.val_add_one] at e
  split at e
  next m =>
    have j := congrArg Fin.val m
    rw [Fin.val_add_one,Fin.val_last] at j
    split at j <;> omega
  rw [Fin.val_add_one] at e
  split at e
  next m => rw [m,Fin.val_last] at e;omega
  omega

theorem simple_rim : (cycleGraph (n+2)).Simple := by
  constructor
  · intro i h
    exact next_ne n i (Sym2.mk_isDiag_iff.mp h).symm
  intro i j h
  rcases Sym2.eq_iff.mp h with k|⟨d,t⟩
  · exact k.1
  exact (two_ne n i (by rw [t,← d])).elim

theorem simple : (wheel n).Simple := apex_simple (simple_rim n)

theorem rim_hamiltonian : (cycleGraph (n+2)).Hamiltonian :=
  Chain.circular_order (ends := (cycleGraph (n+2)).ends) (fun _ _ _ h => h)
    (by omega) (fun x => ⟨x,rfl⟩)

theorem rim_cycle : Chain.CycleEdges (cycleGraph (n+2)).step univ := by
  obtain ⟨A,c,m⟩ := hamilton_edges_iff.mp (rim_hamiltonian n)
  have a : A = univ := eq_univ_of_card _ m
  rwa [← a]

theorem outer : (cycleGraph (n+2)).Outerplanar :=
  outer_of_one_cycle (rim_cycle n) (simple_rim n) (hamilton_connected _ (rim_hamiltonian n))

theorem planar : (wheel n).Planar := (outer n).apex

theorem order : (wheel n).order = n+4 := by simp [UGraph.order]
theorem size : (wheel n).size = 2*(n+3) := by simp [UGraph.size,two_mul]

abbrev edge (i : WheelIndex n) : WheelIndex n ⊕ WheelIndex n := .inl i
abbrev spoke (i : WheelIndex n) : WheelIndex n ⊕ WheelIndex n := .inr i

theorem edge_ends (i : WheelIndex n) : (wheel n).ends (edge n i) = s(some i,some (i+1)) := rfl
theorem spoke_ends (i : WheelIndex n) : (wheel n).ends (spoke n i) = s(none,some i) := rfl

def ringEdges := univ.map (Function.Embedding.inl : WheelIndex n ↪ WheelIndex n ⊕ WheelIndex n)

theorem rim_peripheral : (wheel n).Peripheral (ringEdges n) := by
  have j : (cycleGraph (n+2)).Preserves (wheel n)
      (⟨some,fun _ _ h => Option.some.inj h⟩) Function.Embedding.inl := fun _ => rfl
  refine peripheral_of_joined (j.cycle_map (rim_cycle n)) (Joined.singleton _ none) ?_ ?_
  · rintro v (rfl : v = none) i m
    obtain ⟨b,_,rfl⟩ := mem_map.mp m
    change ¬ none ∈ s(some b,some (b+1))
    simp
  rintro (i|i) t
  · exact (t (mem_map.mpr ⟨i,mem_univ _,rfl⟩)).elim
  exact ⟨none,rfl,Sym2.mem_mk_left ..⟩

theorem rest (i : WheelIndex n) :
    (wheel n).Joined (aside (some i) (some (i+1)) none) := by
  let S := aside (some i) (some (i+1)) none
  intro P s
  have at_mem (t : WheelIndex n) (b : 2 ≤ t.val) : some (i + t) ∈ S := by
    have g : (1 : WheelIndex n).val = 1 := by rw [Fin.val_one]
    refine ⟨fun h => ?_,fun h => ?_,by simp⟩
    · have a := add_left_cancel ((Option.some.inj h).trans (add_zero i).symm)
      rw [a] at b;contradiction
    have a := add_left_cancel (Option.some.inj h)
    rw [a] at b;omega
  have eq (t : WheelIndex n) (b : 2 ≤ t.val) :
      P (some (i+t)) ↔ P (some (i+1+1)) := by
    induction t using Fin.induction with
    | zero => contradiction
    | succ k ih =>
      rw [Fin.val_succ] at b
      have a : k.castSucc + 1 = k.succ := by
        apply Fin.ext
        rw [Fin.val_add_one,if_neg (Fin.castSucc_lt_last k).ne,Fin.val_succ,Fin.val_castSucc]
      by_cases w : k.val = 1
      · have r : k.castSucc = 1 := Fin.ext (by rw [Fin.val_castSucc,w,Fin.val_one])
        rw [← a,r,add_assoc i 1 1]
      have m : 2 ≤ k.castSucc.val := by rw [Fin.val_castSucc];omega
      have y := s _ (at_mem k.castSucc m) _ (at_mem k.succ b)
        (show (wheel n).Adj _ _ from ⟨edge n (i+k.castSucc),
          by rw [edge_ends,add_assoc i k.castSucc 1,a]⟩)
      exact y.symm.trans (ih m)
  have all (z) (m : z ∈ S) : P z ↔ P (some (i+1+1)) := by
    obtain _|x := z
    · exact (m.2.2 rfl).elim
    let t := x-i
    have a : i+t = x := add_sub_cancel _ _
    have k : 2 ≤ t.val := by
      by_contra! j
      have h : t = 0 ∨ t = 1 := by
        rcases (show t.val = 0 ∨ t.val = 1 by omega) with b|b
        · exact .inl (Fin.ext b)
        exact .inr (Fin.ext (by rw [b,Fin.val_one]))
      rcases h with h|h
      · rw [h,add_zero] at a;exact m.1 (congrArg some a.symm)
      rw [h] at a;exact m.2.1 (congrArg some a.symm)
    rw [← a]
    exact eq t k
  exact fun x m y l a => (all y l).mpr ((all x m).mp a)

def faces : Option (WheelIndex n) → Finset (WheelIndex n ⊕ WheelIndex n)
  | none => ringEdges n
  | some i => {edge n i,spoke n (i+1),spoke n i}

theorem peripheral (x : Option (WheelIndex n)) : (wheel n).Peripheral (faces n x) := by
  cases x with
  | none => exact rim_peripheral n
  | some i =>
    exact triangle_peripheral (simple n) (edge_ends n i)
      ((spoke_ends n (i+1)).trans Sym2.eq_swap) (spoke_ends n i) (rest n i)

end Wheel
end Xu.UGraph
