import XuGraph.Chapter04.LocalCuts

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (G : UGraph V E) {x y z : V} {S T : Set V}

def MinimumSide (S : Set V) := ∃ a ∈ S, ∃ b ∉ S, (G.cutFin S).card = Chain.eta G.step a b

theorem smaller_minimum (i : x ∈ S) (j : z ∉ S)
    (u : (G.cutFin S).card = Chain.eta G.step x z) (m : z ∉ T)
    {a b : V} (p : a ∈ S) (q : b ∈ S) (v : a ∈ T) (w : b ∉ T)
    (t : (G.cutFin T).card = Chain.eta G.step a b) :
    G.MinimumSide (S ∩ T) ∧ (S ∩ T).ncard < S.ncard := by
  refine ⟨⟨a,⟨p,v⟩,b,fun f => w f.2,?_⟩,
    Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun e => w (e q).2⟩⟩
  have h := G.cut_symmetric.submod S T
  have k := G.eta_cut (S := S ∪ T) (x := x) (.inl i) (y := z) (fun f => f.elim j m)
  have g := G.eta_cut (S := S ∩ T) (x := a) ⟨p,v⟩ (y := b) (fun f => w f.2)
  omega

theorem pendant_cut [Nontrivial V] :
    ∃ x y, x ≠ y ∧ (G.cutFin {x}).card = Chain.eta G.step x y := by
  obtain ⟨a,b,d⟩ := exists_pair_ne V
  obtain ⟨U,i,j,m⟩ := G.min_side d
  obtain ⟨S,s,lo⟩ := (univ.filter G.MinimumSide).exists_min_image Set.ncard
    ⟨U,mem_filter.mpr ⟨mem_univ _,a,i,b,j,m⟩⟩
  obtain ⟨x,p,z,q,u⟩ := (mem_filter.mp s).2
  have ns : x ≠ z := fun e => q (e ▸ p)
  refine ⟨x,z,ns,?_⟩
  have eq : S = {x} := by
    refine Set.Subset.antisymm (fun y r => ?_) (Set.singleton_subset_iff.mpr p)
    by_contra hy
    obtain ⟨T,v,w,t⟩ := G.min_side (show x ≠ y from Ne.symm hy)
    have never {B : Set V} (a : G.MinimumSide B ∧ B.ncard < S.ncard) :=
      (lo B (mem_filter.mpr ⟨mem_univ _,a.1⟩)).not_gt a.2
    by_cases h : z ∈ T
    · exact never (G.smaller_minimum p q u (T := Tᶜ) (fun f => f h) r p w
        (fun f => f v) (by rw [G.cut_symmetric.compl,t,G.eta_symm]))
    exact never (G.smaller_minimum p q u h p r v w t)
  exact eq ▸ u

theorem mader [Nontrivial V] [DecidableEq V] (a : ∀ e, ¬ G.Loop e) :
    ∃ x y, x ≠ y ∧ Chain.eta G.step x y = min (G.degree x) (G.degree y) := by
  obtain ⟨x,y,d,t⟩ := G.pendant_cut
  rw [G.trivial_cut a] at t
  exact ⟨x,y,d,(G.eta_degree a d).antisymm ((min_le_left _ _).trans t.le)⟩

end Xu.UGraph
