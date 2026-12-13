import XuGraph.Chapter03.DMPLabels
import XuGraph.Chapter03.FlagPair
import XuGraph.Chapter03.DualSpaces

namespace Xu.DMP
open Set UGraph
open scoped Classical

section
variable {V E : Type*} {G : UGraph V E}

theorem joined_graph (k : G.Robust univ) : G.Connected := by
  intro x y
  obtain ⟨p,_⟩ := k.2.1.path_in (x := x) (y := y) trivial trivial
  exact p.reach

theorem even_step [DecidableEq V] (s : G.Simple) {A : Finset E}
    (h : G.EvenOn A) {v : V} {e : E} (m : e ∈ A) (u : G.Inc e v) :
    ∃ i ∈ A, i ≠ e ∧ G.Inc i v := by
  by_contra! a
  have k : G.degreeOn A v = 1 := by
    rw [degreeOn,Finset.sum_eq_single_of_mem e m,G.mult_inc s.1,if_pos u]
    intro j l d
    rw [G.mult_inc s.1,if_neg (a _ l d)]
  have q := h v
  rw [k] at q
  simp at q

variable [Fintype V] [Fintype E] (R : G.PlaneGraph)
theorem dual_constant (s : G.Simple) (n : 3 ≤ G.order) (k : G.Robust univ)
    (f : R.Face → Prop) (v : V)
    (h : ∀ e, G.Inc e v → (f (R.firstFace e) ↔ f (R.secondFace e)))
    (i : E) (a : G.Inc i v) (j : E) (b : G.Inc j v) : f (R.firstFace i) ↔ f (R.firstFace j) := by
  obtain ⟨y,m,_⟩ := k.neighbor n v
  have d : Chain.CycleEdges R.dual.step (G.vertexCuts v) :=
    (R.bond_cycle _).mp ((G.bond_iff_joined (joined_graph k) (singleton_nonempty v)
      ⟨y,m.symm⟩).mpr ⟨Joined.singleton _ _,by rw [show ({v} : Set V)ᶜ = univ \ {v} from by ext; simp];exact k.2.2 v⟩)
  have u (e) (a1 : e ∈ G.vertexCuts v) (x : R.Face) (c : R.dual.Inc e x) :
      f (R.firstFace e) ↔ f x := by
    rcases Sym2.mem_iff.mp (show x ∈ s(R.firstFace e,R.secondFace e) from c) with rfl|rfl
    · exact Iff.rfl
    exact h _ ((inc_cut_iff s.1).mp a1)
  exact spread_cycle d ((inc_cut_iff s.1).mpr a) (fun e => f (R.firstFace i) ↔ f (R.firstFace e))
    Iff.rfl (fun _ r _ t _ c b q => q.trans ((u _ r _ c).trans (u _ t _ b).symm)) _
    ((inc_cut_iff s.1).mpr b)

end

variable {m n : ℕ} [Nonempty (Fin n)] {E : Fin m → Fin n × Fin n}

theorem has_surface (s : (Grid.graph E).Simple) (hn : 3 ≤ n)
    (k : (Grid.graph E).Robust univ) (w : (Grid.graph E).Planar) : Nonempty (Surface (net E)) := by
  obtain ⟨R⟩ := w
  have n1 : 3 ≤ (Grid.graph E).order := by simpa [order] using hn
  obtain ⟨_,_,i,_⟩ := k.neighbor n1 (Classical.arbitrary _)
  letI : Nonempty (Fin m) := ⟨i⟩
  let inv := Function.invFun (tag E)
  have back : Function.LeftInverse inv (tag E) := Function.leftInverse_invFun (tag_inj s)
  refine ⟨⟨R.Face,fun e => R.firstFace (inv e),fun e => R.secondFace (inv e),?_,?_,?_⟩⟩
  · intro r a
    obtain ⟨T,t⟩ := (R.dual_even_cut _).mp (row_even s a)
    refine ⟨(· ∈ T),fun e m => ?_⟩
    obtain ⟨j,rfl⟩ := mem_net.mp m
    dsimp only
    rw [back j,← R.dual_cross,← t,in_row]
  · intro f v e l u q
    let x : Fin n := ⟨v,tag_bound l u⟩
    obtain ⟨j,rfl⟩ := mem_net.mp l
    dsimp only at q
    rw [back] at q
    have h : (Grid.graph E).EvenOn (R.dual.cutFin {a | f a}) :=
      (R.dual_even_cut _).mpr ⟨_,fun _ => R.dual.mem_cutFin⟩
    have t : j ∈ R.dual.cutFin {a | f a} := R.dual.mem_cutFin.mpr ((R.dual_cross _ _).mpr q)
    obtain ⟨b,m,bj,z⟩ := even_step s h (v := x) t (tag_inc.mp u)
    refine ⟨tag E b,tag_mem E b,tag_inc.mpr z,fun d => bj (tag_inj s d),?_⟩
    dsimp only
    rw [back b]
    exact (R.dual_cross _ _).mp (R.dual.mem_cutFin.mp m)
  intro f v h e l u z a b
  let x : Fin n := ⟨v,tag_bound l u⟩
  obtain ⟨j,rfl⟩ := mem_net.mp l
  obtain ⟨t,rfl⟩ := mem_net.mp a
  dsimp only
  rw [back,back]
  apply dual_constant R s n1 k f x _ j (tag_inc.mp u) t (tag_inc.mp b)
  intro e a
  simpa only [back e] using h _ (tag_mem E e) (tag_inc.mpr a)

theorem blocked_nonplanar (s : (Grid.graph E).Simple) (hn : 3 ≤ n)
    (k : (Grid.graph E).Robust univ) {r : Route} {a b : Stage} {q : List Move}
    (u : start (edgeList E) r = some a) (v : a.run q = some b) (j : b.obstruction.isSome) :
    (Grid.graph E).Nonplanar := by
  intro w
  obtain ⟨S⟩ := has_surface s hn k w
  rw [S.no_obstruction u v] at j
  contradiction

end Xu.DMP
