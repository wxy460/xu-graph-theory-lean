import XuGraph.Chapter06.SmallTriangleFree

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {v : V} {c : Fin 5 → V}

structure PentagonFrame (G : UGraph V E) (v : V) (c : Fin 5 → V) : Prop where
  free : G.NoTriangle
  bad : ¬ G.Colorable 3
  far : ∀ i, c i ∈ G.farSide v
  step : ∀ i, G.Adj (c i) (c (i+1))

namespace PentagonFrame
variable (p : G.PentagonFrame v c)
include p

def side (i j : Fin 5) := i+1 = j ∨ j+1 = i

instance (i j : Fin 5) : Decidable (side i j) := inferInstanceAs (Decidable (i+1 = j ∨ j+1 = i))

theorem along {i j} (a : side i j) : G.Adj (c i) (c j) := by
  rcases a with rfl|rfl
  · exact p.step _
  exact G.adj_symm (p.step _)

theorem injective : Function.Injective c := by
  have n : ∀ i j, i ≠ j → ∃ a b, side i a ∧ side a b ∧ side j b := by decide +kernel
  intro i j e
  by_contra t
  obtain ⟨a,b,l,m,r⟩ := n i j t
  exact p.free _ _ _ (p.along l) (e.symm ▸ p.along r) (p.along m)

theorem adj {i j} : G.Adj (c i) (c j) ↔ side i j := by
  refine ⟨fun e => ?_,p.along⟩
  by_contra n
  have k : ∀ i j, ¬side i j → ∃ a, side a i ∧ side a j := by decide +kernel
  obtain ⟨a,b,d⟩ := k i j n
  exact p.free _ _ _ (p.along b) (p.along d) e

def spare (G : UGraph V E) (v : V) (c : Fin 5 → V) := G.farSide v \ range c

theorem spare_card [Finite V] :
    (spare G v c).ncard + 5 = (G.farSide v).ncard := by
  have i : range c ⊆ G.farSide v := range_subset_iff.mpr p.far
  have l := ncard_le_ncard i
  rw [spare,ncard_diff i,ncard_range_of_injective p.injective,Nat.card_fin]
  rw [ncard_range_of_injective p.injective,Nat.card_fin] at l
  omega

def palette (i j : Fin 5) : Fin 3 :=
  if j = i then 0 else if j = i+1 ∨ j = i+3 then 1 else 2

noncomputable def paint (c : Fin 5 → V) (i : Fin 5) (x : V) : Fin 3 :=
  if x ∈ range c then palette i (Function.invFun c x) else 0

theorem on_five (i j) : paint c i (c j) = palette i j := by
  rw [paint,if_pos (mem_range_self _),Function.leftInverse_invFun p.injective j]

theorem well_colored (i : Fin 5) (h : ∀ w ∈ spare G v c, ¬G.Adj w (c i))
    (few : (spare G v c).Subsingleton) :
    G.ProperOn {x | ¬G.Adj v x} (paint c i) := by
  have z (x) (a : ¬G.Adj v x) (n : x ∉ range c) : ¬G.Adj x (c i) := by
    by_cases b : x = v
    · rw [b]; exact (p.far i).2
    exact h x ⟨⟨b,a⟩,n⟩
  have r (x) (n : x ∉ range c) : paint c i x = 0 := if_neg n
  have m : ∀ i j l, side j l → palette i j ≠ palette i l := by decide +kernel
  have k : ∀ i j, palette i j = 0 → j = i := by decide +kernel
  intro x a y b e
  by_cases u : x ∈ range c <;> by_cases w : y ∈ range c
  · obtain ⟨j,rfl⟩ := u
    obtain ⟨l,rfl⟩ := w
    rw [p.on_five,p.on_five]
    exact m _ _ _ (p.adj.mp e)
  · obtain ⟨j,rfl⟩ := u
    rw [p.on_five,r _ w]
    intro q
    exact z _ b w (k _ _ q ▸ G.adj_symm e)
  · obtain ⟨j,rfl⟩ := w
    rw [p.on_five,r _ u]
    intro q
    exact z _ a u (k _ _ q.symm ▸ e)
  have ax : x ≠ v := by rintro rfl;exact b e
  have by' : y ≠ v := by rintro rfl;exact a (G.adj_symm e)
  exact (p.free.loopless.ne e (few (show x ∈ spare G v c from ⟨⟨ax,a⟩,u⟩)
    (show y ∈ spare G v c from ⟨⟨by',b⟩,w⟩))).elim

theorem blocked {f : V → Fin 3} (q : G.ProperOn {x | ¬G.Adj v x} f) :
    ∃ u, G.Adj v u ∧ ∀ i, ∃ x, ¬G.Adj v x ∧ G.Adj u x ∧ f x = i := by
  by_contra! no
  have r (u) : ∃ i, G.Adj v u → ∀ x, ¬G.Adj v x → G.Adj u x → f x ≠ i := by
    by_cases a : G.Adj v u
    · obtain ⟨i,w⟩ := no u a
      exact ⟨i,fun _ => w⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose g t using r
  apply p.bad
  refine ⟨fun x => if G.Adj v x then g x else f x,?_⟩
  intro x y e
  by_cases a : G.Adj v x <;> by_cases b : G.Adj v y <;> simp only [a,b,if_pos,if_neg,not_false_eq_true]
  · exact (p.free _ _ _ a b e).elim
  · exact (t x a _ b e).symm
  · exact t y b _ a (G.adj_symm e)
  exact q _ a _ b e

theorem force (i : Fin 5) (h : ∀ w ∈ spare G v c, ¬G.Adj w (c i))
    (few : (spare G v c).Subsingleton) :
    ∃ u, G.Adj v u ∧ G.Adj u (c (i-1)) ∧ G.Adj u (c (i+1)) := by
  obtain ⟨u,a,q⟩ := p.blocked (p.well_colored i h few)
  have d (b : Fin 3) (n : b ≠ 0) : ∃ j, G.Adj u (c j) ∧ palette i j = b := by
    obtain ⟨x,_,e,r⟩ := q b
    have m : x ∈ range c := by
      by_contra t
      rw [paint,if_neg t] at r
      exact n r.symm
    obtain ⟨j,rfl⟩ := m
    exact ⟨j,e,(p.on_five i j).symm.trans r⟩
  obtain ⟨j,b,w⟩ := d 2 (by decide)
  obtain ⟨l,g,t⟩ := d 1 (by decide)
  have key : ∀ i j l, palette i j = 2 → palette i l = 1 → ¬side j l →
      j = i-1 ∧ l = i+1 := by decide +kernel
  obtain ⟨rfl,rfl⟩ := key i j l w t (fun o => p.free _ _ _ b g (p.along o))
  exact ⟨u,a,b,g⟩

end PentagonFrame
end Xu.UGraph
