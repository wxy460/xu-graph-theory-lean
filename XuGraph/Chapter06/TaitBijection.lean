import XuGraph.Chapter06.Tait

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace Tait

def difference (x y : Fin 4) : Fin 3 :=
  hue ((toBits x).1 != (toBits y).1) ((toBits x).2 != (toBits y).2)

theorem difference_symm : ∀ x y, difference x y = difference y x := by decide +kernel

theorem difference_cancel : ∀ x y z, x ≠ y → x ≠ z →
    difference x y = difference x z → y = z := by decide +kernel

def ink (H : UGraph V E) (c : V → Fin 4) (e : E) : Fin 3 :=
  difference (c (H.startAt e)) (c (H.finishAt e))

theorem ink_at {c : V → Fin 4} (m : G.ends e = s(x,y)) : ink G c e = difference (c x) (c y) := by
  rcases Sym2.eq_iff.mp ((G.at_pair e).trans m) with h|h
  · rw [ink,h.1,h.2]
  rw [ink,h.1,h.2,difference_symm]

theorem unique_ink (h : G.Connected) {c d : V → Fin 4} (p : G.Proper 4 c)
    (q : G.Proper 4 d) (i : ink G c = ink G d) (a : c x = d x) : c = d := by
  funext y
  induction h x y with
  | refl => exact a
  | @tail u v _ j ih =>
    obtain ⟨e,t⟩ := j
    have b := congrFun i e
    rw [ink_at t,ink_at t,ih] at b
    exact difference_cancel _ _ _ (ih ▸ p u v ⟨e,t⟩) (q u v ⟨e,t⟩) b

variable [Fintype E]

theorem mark_bit [DecidableEq E] {S : Set V} (c : V → Bool) (m : ∀ v, v ∈ S ↔ c v = true) (e : E) :
    decide (e ∈ G.cutFin S) = (c (G.startAt e) != c (G.finishAt e)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,G.mem_cutFin,G.sides (G.at_pair e).symm,m,m]
  cases c (G.startAt e) <;> cases c (G.finishAt e) <;> decide

theorem ink_bits [DecidableEq E] (G : UGraph V E) (S T : Set V) (e : E) :
    ink G (paint S T) e =
      hue (decide (e ∈ G.cutFin S)) (decide (e ∈ G.cutFin T)) := by
  have a (x : V) : bits (paint S T x) = (decide (x ∈ S),decide (x ∈ T)) := bits.apply_symm_apply _
  have f (x : V) : x ∈ S ↔ (bits (paint S T x)).1 := by rw [a];simp
  have g (x : V) : x ∈ T ↔ (bits (paint S T x)).2 := by rw [a];simp
  rw [mark_bit _ f e,mark_bit _ g e]
  rfl

theorem normalized_cut {A : Finset E} (b : G.CutEdges A) (x : V) :
    ∃ S, x ∉ S ∧ G.cutFin S = A := by
  obtain ⟨S,t⟩ := b
  have w : G.cutFin S = A := by ext;rw [G.mem_cutFin,t]
  by_cases d : x ∈ S
  · exact ⟨Sᶜ,fun n => n d,(G.cutFin_compl S).trans w⟩
  exact ⟨S,d,w⟩

variable [Fintype V] [DecidableEq V] [DecidableEq E] (R : G.PlaneGraph)

theorem edge_from_faces (l : G.Loopless) (r : G.Cubic) {c : R.Face → Fin 4}
    (p : R.dual.Proper 4 c) : G.EdgeColoring 3 (ink R.dual c) := by
  let S : Set R.Face := {U | (bits (c U)).1}
  let T : Set R.Face := {U | (bits (c U)).2}
  have d : paint S T = c := by funext i;simp [paint,S,T]
  have t (A : Set R.Face) : G.EvenOn (R.dual.cutFin A) :=
    (R.dual_even_cut _).mpr ⟨A,fun _ => R.dual.mem_cutFin⟩
  rw [← d,show ink R.dual (paint S T) = _ from funext (ink_bits R.dual S T)]
  exact cover_paints l r (t S) (t T) ((paint_cuts S T).mp (d.symm ▸ p))

theorem faces_from_edges (l : G.Loopless) (r : G.Cubic) {d : E → Fin 3}
    (p : G.EdgeColoring 3 d) (U : R.Face) :
    ∃! c, R.dual.Proper 4 c ∧ c U = 0 ∧ ink R.dual c = d := by
  obtain ⟨S,s,a⟩ := normalized_cut ((R.dual_even_cut _).mp (pair_even l r p 0)) U
  obtain ⟨T,t,b⟩ := normalized_cut ((R.dual_even_cut _).mp (pair_even l r p 1)) U
  have good : R.dual.Proper 4 (paint S T) := by
    rw [paint_cuts,a,b,Finset.eq_univ_iff_forall]
    intro i
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have z : paint S T U = 0 := by simp [paint,s,t];rfl
  have e : ink R.dual (paint S T) = d := by
    funext i
    rw [ink_bits,a,b]
    have f (k : Fin 3) :
        decide (i ∈ Finset.univ.filter fun j => d j ≠ k) = decide (d i ≠ k) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [f,f]
    exact (show ∀ u : Fin 3, hue (decide (u ≠ 0)) (decide (u ≠ 1)) = u by decide) _
  exact ⟨paint S T,⟨good,z,e⟩,fun c h =>
    unique_ink R.dual_connected h.1 good (h.2.2.trans e.symm) (h.2.1.trans z.symm)⟩

end Tait

end

end Xu.UGraph
