import XuGraph.Chapter07.SwapGraph

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

theorem same_endpoints {a b : V} (h : x ≠ y) (e : swap x y = swap a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have m := DFunLike.congr_fun e x
  rw [swap_apply_left,swap_apply_def] at m
  split at m
  next q => exact Or.inl ⟨q,m⟩
  split at m
  next q => exact Or.inr ⟨q,m⟩
  exact (h m.symm).elim

theorem base_mono (h : S ⊆ T) : base S ≤ base T :=
  fun _ _ i => ⟨i.1,h i.2⟩

theorem reflects (a : Only S) (i : base S ≤ base T) : S ⊆ T := by
  intro q j
  obtain ⟨x,y,d,rfl⟩ := a _ j
  exact (i (show (base S).Adj x y from ⟨d,j⟩)).2

variable [Fintype V]

def generators (G : SimpleGraph V) :=
  univ.filter (fun p : Perm V => ∃ x y, G.Adj x y ∧ swap x y = p)

theorem just (G : SimpleGraph V) : Only (generators G) := by
  intro q j
  obtain ⟨x,y,d,rfl⟩ := (mem_filter.mp j).2
  exact ⟨x,y,d.ne,rfl⟩

theorem original (G : SimpleGraph V) (x y : V) :
    swap x y ∈ generators G ↔ G.Adj x y := by
  constructor
  · intro i
    obtain ⟨u,v,d,h⟩ := (mem_filter.mp i).2
    rcases same_endpoints d.ne h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d
    exact d.symm
  exact fun h => mem_filter.mpr ⟨mem_univ _,x,y,h,rfl⟩

theorem recover (G : SimpleGraph V) : base (generators G) = G := by
  ext x y
  change x ≠ y ∧ swap x y ∈ generators G ↔ _
  rw [original,and_iff_right_of_imp (fun i => i.ne)]

theorem again (a : Only S) : generators (base S) = S :=
  Subset.antisymm (reflects (just _) (recover _).le) (reflects a (recover _).ge)

theorem tree [Nonempty V] (a : Only S) :
    MinimalGenerating S ↔ (base S).IsTree := by
  rw [SimpleGraph.isTree_iff_minimal_connected]
  constructor
  · intro h
    refine ⟨(generate a).mp h.1,fun G c l => ?_⟩
    have i := reflects (just G) ((recover G).le.trans l)
    have j : Generates (generators G) := (generate (just G)).mpr (by rwa [recover])
    have q : S ⊆ generators G := Classical.byContradiction fun b => h.2 _ ⟨i,b⟩ j
    exact (base_mono q).trans (recover G).le
  intro h
  refine ⟨(generate a).mpr h.1,fun T b g => b.2 (reflects a ?_)⟩
  exact h.2 ((generate (a.sub b.1)).mp g) (base_mono b.1)

theorem minimal_connected [Nonempty V] (G : SimpleGraph V) :
    MinimalGenerating (generators G) ↔ G.IsTree := by rw [tree (just _),recover]

end Swaps

end Cayley

end
end Xu
