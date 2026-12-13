import XuGraph.Chapter06.BoundaryColor

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

variable {S T : Set V} {c : V → Fin 4} {x y : V}

namespace ProperOn

def palette (T : Set V) (c : V → Fin 4) (i j : Fin 4) := {v ∈ T | c v = i ∨ c v = j}

theorem swap_along (h : G.ProperOn T c) {i j : Fin 4} (x : V) :
    G.ProperOn T (fun v => if v ∈ G.island (palette T c i j) x then Equiv.swap i j (c v) else c v) := by
  let R := G.island (palette T c i j) x
  have diff (u v) (a : u ∈ R) (b : v ∉ R) (t : v ∈ T) (e : G.Adj u v) :
      Equiv.swap i j (c u) ≠ c v := by
    rcases a.1.2 with k|k
    · rw [k,Equiv.swap_apply_left]
      exact fun w => b (island_step a ⟨t,.inr w.symm⟩ e)
    rw [k,Equiv.swap_apply_right]
    exact fun w => b (island_step a ⟨t,.inl w.symm⟩ e)
  intro u p v q e
  change (if u ∈ R then Equiv.swap i j (c u) else c u) ≠
    (if v ∈ R then Equiv.swap i j (c v) else c v)
  split <;> rename_i a <;> split <;> rename_i b
  · exact (Equiv.swap i j).injective.ne (h _ p _ q e)
  · exact diff _ _ a b q e
  · exact (diff _ _ b a p (G.adj_symm e)).symm
  exact h _ p _ q e

end ProperOn

namespace Cap

variable {a b d w : V}

def Separated (G : UGraph V E) (T : Set V) (a b d w : V) :=
  ∃ c : V → Fin 4, G.ProperOn T c ∧ c a = c d ∧ c b ≠ c w

theorem need_chain (p : G.ProperOn T c) (ha : a ∈ T) (u : c a = c d) (v : c b = c w)
    (n : c a ≠ c b) {i : Fin 4} (s : i ≠ c a) (t : i ≠ c b)
    (k : ¬ Separated G T b a w d) : d ∈ G.island (ProperOn.palette T c (c a) i) a := by
  let A := G.island (ProperOn.palette T c (c a) i) a
  have m : a ∈ A := G.island_self ⟨ha,.inl rfl⟩
  have f : b ∉ A := fun j => j.1.2.elim (Ne.symm n) (Ne.symm t)
  have g : w ∉ A := fun j => j.1.2.elim (fun o => n (v.trans o).symm) (fun o => t (v.trans o).symm)
  change d ∈ A
  by_contra e
  apply k
  refine ⟨_,p.swap_along (i := c a) (j := i) a,?_,?_⟩
  · rw [if_neg f,if_neg g,v]
  rw [if_pos m,if_neg e,Equiv.swap_apply_left,← u]
  exact s

theorem branch (i : a ∈ T) (n : a ≠ d) {j : Fin 4}
    (m : d ∈ G.island (ProperOn.palette T c (c a) j) a) :
    ∃ A : G.Cluster, a ∈ A.carrier ∧ G.AdjSets A.carrier {d} ∧
      ∀ u ∈ A.carrier, u ∈ T ∧ u ≠ d ∧ (c u = c a ∨ c u = j) := by
  let L := ProperOn.palette T c (c a) j
  let B := G.island (L \ {d}) a
  have p : a ∈ L := ⟨i,.inl rfl⟩
  have q : a ∈ L \ {d} := ⟨p,n⟩
  have t : a ∈ B := G.island_self q
  obtain ⟨x,g,_,y,u,z,e⟩ := (G.island_joined p).exit (G.island_self p) m t
    (fun k => k.1.2 rfl)
  have r : y = d := by_contra fun k => z (island_step g ⟨u.1,k⟩ e)
  exact ⟨⟨B,⟨a,t⟩,G.island_joined q⟩,t,⟨x,g,y,r,e⟩,fun _ v => ⟨v.1.1.1,v.1.2,v.1.1.2⟩⟩

end Cap

end

end Xu.UGraph
