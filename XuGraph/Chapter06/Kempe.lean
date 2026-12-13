import XuGraph.Chapter06.GreedyOrder
import XuGraph.Chapter03.ForbiddenClusters
import XuGraph.Chapter03.TwoTerminals

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {r a b : V} {k : ℕ} {f : V → Fin k}

def twoColors (r : V) (f : V → Fin k) (i j : Fin k) :=
  {z | z ≠ r ∧ (f z = i ∨ f z = j)}

noncomputable def interchange (G : UGraph V E) (r : V) (f : V → Fin k) (a b : V) (z : V) :=
  if z ∈ G.island (twoColors r f (f a) (f b)) a then
    Equiv.swap (f a) (f b) (f z) else f z

theorem ProperOn.interchange (p : G.ProperOn {r}ᶜ f) (a b : V) :
    G.ProperOn {r}ᶜ (G.interchange r f a b) := by
  let S := twoColors r f (f a) (f b)
  let T := G.island S a
  have g (x y) (u : x ∈ T) (v : y ∉ T) (n : y ≠ r) (e : G.Adj x y) :
      Equiv.swap (f a) (f b) (f x) ≠ f y := by
    have t : f y ≠ f a ∧ f y ≠ f b :=
      ⟨fun h => v (island_step u ⟨n,.inl h⟩ e),fun h => v (island_step u ⟨n,.inr h⟩ e)⟩
    rcases u.1.2 with w|w
    · rw [w,Equiv.swap_apply_left];exact t.2.symm
    rw [w,Equiv.swap_apply_right];exact t.1.symm
  intro x i y j e
  change (if x ∈ T then Equiv.swap (f a) (f b) (f x) else f x) ≠
    (if y ∈ T then Equiv.swap (f a) (f b) (f y) else f y)
  split <;> rename_i u <;> split <;> rename_i v
  · exact (Equiv.swap _ _).injective.ne (p _ i _ j e)
  · exact g x y u v j e
  · exact (g y x v u i (G.adj_symm e)).symm
  exact p _ i _ j e

theorem ProperOn.injective_neighbors [Fintype V] (p : G.ProperOn {r}ᶜ f)
    (l : G.Loopless) (d : (G.lastSet r).card ≤ k) (n : ¬G.Colorable k) :
    InjOn f {z | G.Adj r z} ∧ (G.lastSet r).card = k := by
  have ge : k ≤ ((G.lastSet r).image f).card := by
    by_contra! u
    obtain ⟨g,t,_⟩ := p.extend_last l (x := r) (fun h => h rfl) u
      (fun _ _ e => (G.lastSet_mem _ _).mpr e)
    rw [show insert r ({r}ᶜ : Set V) = univ by ext;simp;tauto] at t
    exact n (paintable_univ.mp ⟨g,t⟩)
  have m := Finset.card_image_iff.mp (Finset.card_image_le.antisymm (d.trans ge))
  exact ⟨fun x i y j => m ((G.lastSet_mem r x).mpr i) ((G.lastSet_mem r y).mpr j),
    d.antisymm (ge.trans Finset.card_image_le)⟩

theorem ProperOn.required_chain [Fintype V] (p : G.ProperOn {r}ᶜ f)
    (l : G.Loopless) (d : (G.lastSet r).card ≤ k) (n : ¬G.Colorable k)
    (i : G.Adj r a) (j : G.Adj r b) (h : a ≠ b) :
    b ∈ G.island (twoColors r f (f a) (f b)) a := by
  by_contra u
  have q := ((p.interchange a b).injective_neighbors l d n).1
  have m : a ∈ G.island (twoColors r f (f a) (f b)) a :=
    G.island_self ⟨(l.ne i).symm,Or.inl rfl⟩
  apply h (q (show a ∈ {z | G.Adj r z} from i) (show b ∈ {z | G.Adj r z} from j) _)
  rw [UGraph.interchange,if_pos m,UGraph.interchange,if_neg u,Equiv.swap_apply_left]

theorem kempe_branch (i : a ≠ r) (h : a ≠ b)
    (m : b ∈ G.island (twoColors r f (f a) (f b)) a) :
    ∃ A : G.Cluster, a ∈ A.carrier ∧ G.AdjSets A.carrier {b} ∧
      ∀ u ∈ A.carrier, u ≠ r ∧ u ≠ b ∧ (f u = f a ∨ f u = f b) := by
  let S := twoColors r f (f a) (f b)
  let T := G.island (S \ {b}) a
  have u : a ∈ S := ⟨i,.inl rfl⟩
  have v : a ∈ S \ {b} := ⟨u,h⟩
  have w : a ∈ T := G.island_self v
  obtain ⟨x,g,_,y,j,t,e⟩ := (G.island_joined u).exit (G.island_self u) m w
    (fun z => z.1.2 rfl)
  have eq : y = b := by_contra fun z => t (island_step g ⟨j.1,z⟩ e)
  exact ⟨⟨T,⟨a,w⟩,G.island_joined v⟩,w,⟨x,g,y,eq,e⟩,fun _ z => ⟨z.1.1.1,z.1.2,z.1.1.2⟩⟩

end Xu.UGraph
