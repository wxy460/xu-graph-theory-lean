import XuGraph.Chapter06.FaceColors
import XuGraph.Chapter03.DualTriangulation
import XuGraph.Chapter06.EdgeIndex

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace Tait

variable [Fintype E] [DecidableEq E]

def toBits : Fin 4 → Bool × Bool :=
  ![(false,false),(false,true),(true,false),(true,true)]

def ofBits (p : Bool × Bool) : Fin 4 := if p.1 then (if p.2 then 3 else 2)
  else if p.2 then 1 else 0

def bits : Fin 4 ≃ Bool × Bool where
  toFun := toBits
  invFun := ofBits
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def paint (S T : Set V) (x : V) := bits.symm (decide (x ∈ S),decide (x ∈ T))

theorem paint_eq {S T : Set V} :
    paint S T x = paint S T y ↔ (x ∈ S ↔ y ∈ S) ∧ (x ∈ T ↔ y ∈ T) := by
  simp [paint,Prod.mk.injEq]

theorem paint_cuts (S T : Set V) :
    G.Proper 4 (paint S T) ↔ G.cutFin S ∪ G.cutFin T = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  constructor
  · intro h a
    obtain ⟨⟨u,v⟩,r⟩ := Sym2.mk_surjective (G.ends a)
    have t := h u v ⟨a,r.symm⟩
    rw [Finset.mem_union,G.mem_cutFin,G.mem_cutFin,G.sides r.symm,G.sides r.symm]
    exact not_and_or.mp (mt paint_eq.mpr t)
  rintro h u v ⟨a,r⟩ q
  have t := h a
  rw [Finset.mem_union,G.mem_cutFin,G.mem_cutFin,G.sides r,G.sides r] at t
  exact t.elim (· (paint_eq.mp q).1) (· (paint_eq.mp q).2)

theorem four_cuts (G : UGraph V E) : G.Colorable 4 ↔
    ∃ A B : Finset E, G.CutEdges A ∧ G.CutEdges B ∧ A ∪ B = Finset.univ := by
  constructor
  · rintro ⟨c,h⟩
    let S : Set V := {x | (bits (c x)).1}
    let T : Set V := {x | (bits (c x)).2}
    have d : paint S T = c := by
      funext i
      simp [paint,S,T]
    refine ⟨_,_,⟨S,fun _ => G.mem_cutFin⟩,⟨T,fun _ => G.mem_cutFin⟩,(paint_cuts S T).mp ?_⟩
    exact d.symm ▸ h
  rintro ⟨A,B,⟨S,s⟩,⟨T,t⟩,u⟩
  have a : G.cutFin S = A := by ext i;rw [G.mem_cutFin,s]
  have b : G.cutFin T = B := by ext i;rw [G.mem_cutFin,t]
  exact ⟨_,(paint_cuts S T).mpr (by rw [a,b,u])⟩

variable [DecidableEq V]

theorem face_cover (R : G.PlaneGraph) [Fintype V] (h : ∀ a, ¬G.Bridge a) :
    R.FaceColorable 4 ↔ ∃ A B : Finset E, G.EvenOn A ∧ G.EvenOn B ∧ A ∪ B = Finset.univ := by
  letI := R.faces_finite
  have l : R.dual.Loopless := fun e t => h e ((R.dual_loop e).mp t)
  rw [← R.face_le,R.bridgeless_chi h,l.chi_le,four_cuts]
  simp only [R.dual_even_cut]

end Tait

end

end Xu.UGraph
