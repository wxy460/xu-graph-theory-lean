import XuGraph.Chapter06.PrescribedColors
import XuGraph.Chapter03.PlanarBlocks
import XuGraph.Chapter01.LongPaths

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ}

theorem critical_one_exception : ∃ E : Type, ∃ K : UGraph (Fin 1) E,
    K.Simple ∧ K.HasChromaticNumber 1 ∧ ∀ H : Subgraph K.Inc, ¬ (K.restrict H).Critical 1 := by
  obtain ⟨E,K,_,s,h⟩ := small_complete 0
  exact ⟨E,K,s.1,h,fun _ b => (show ¬ 2 ≤ 1 by decide) b.two⟩

theorem Robust.enlarge [Finite V] {S : Set V} (r : G.Robust S) :
    ∃ T : Set V, ∃ n : T.Nonempty, S ⊆ T ∧ G.IsBlock (.induced G.Inc T n) := by
  let C : Set (Set V) := {T | S ⊆ T ∧ G.Robust T}
  obtain ⟨T,⟨s,t⟩,m⟩ := (Set.toFinite C).exists_maximal ⟨S,Subset.rfl,r⟩
  exact ⟨T,t.1,s,(G.isBlock_iff _).mpr
    ⟨fun _ a => a,subset_univ _,t,fun _ _ g l => m ⟨s.trans l,g⟩ l⟩⟩

theorem colorable_iff_blocks [Finite V] [Finite E] (l : G.Loopless) :
    G.Colorable k ↔ ∀ H : Subgraph G.Inc, G.IsBlock H → (G.restrict H).Colorable k := by
  refine ⟨fun h H _ => h.restrict H,fun b => ?_⟩
  apply l.chi_le.mp
  by_cases a : 2 ≤ G.chi
  · obtain ⟨H,h⟩ := l.chi_spec.critical a
    obtain ⟨T,n,s,t⟩ := (G.robust_of_block H h.robust.block).enlarge
    obtain ⟨c,p⟩ := (paintable_iff n).mpr (b _ t)
    exact h.value.2 (show (G.restrict H).Colorable k from
      ⟨fun x => c x.val,fun x y e => p _ (s x.property) _ (s y.property) (G.restrict_adj H _ _ e)⟩)
  obtain ⟨x⟩ := G.vertices
  have r : G.Robust {x} := by
    have j {S : Set V} (i : S ⊆ {x}) : G.Joined S :=
      fun _ _ _ m _ n t => (show _ = _ from (show _ = x from i m).trans (Eq.symm (i n))) ▸ t
    exact ⟨singleton_nonempty _,j Subset.rfl,fun _ => j diff_subset⟩
  obtain ⟨_,_,_,t⟩ := r.enlarge
  have := (b _ t).positive
  omega

theorem HasChromaticNumber.block_max [Finite V] [Finite E] (a : G.HasChromaticNumber k) :
    IsGreatest {m | ∃ H : Subgraph G.Inc, G.IsBlock H ∧ (G.restrict H).HasChromaticNumber m} k := by
  have l := Colorable.loopless a.1
  refine ⟨?_,?_⟩
  · by_contra n
    have q : G.Colorable (k-1) := by
      apply (colorable_iff_blocks l).mpr
      intro H t
      have h := (l.restrict H).chi_spec
      have u := h.2 (Colorable.restrict a.1 H)
      have d : (G.restrict H).chi ≠ k := fun e => n ⟨H,t,e ▸ h⟩
      exact (l.restrict H).chi_le.mp (by omega)
    have := a.2 q
    have := a.pos
    omega
  rintro _ ⟨H,_,b⟩
  exact b.2 (Colorable.restrict a.1 H)

theorem HasChromaticNumber.long_path [Fintype V] [Fintype E]
    (a : G.HasChromaticNumber k) :
    ∃ x y, ∃ p : G.Walk x y, p.Simple ∧ p.Path ∧ k ≤ p.length+1 := by
  by_cases l : 2 ≤ k
  · obtain ⟨H,h⟩ := a.critical l
    obtain ⟨x,y,p,_,m,t⟩ := (G.restrict H).long_path h.simple
    obtain ⟨q,f,w⟩ := p.map_vertices (T := G.step) Subtype.val
      (fun i u v e => G.restrict_adj H u v ⟨i,e⟩)
    have b : q.Simple := by rw [Chain.Simple,f];exact List.Nodup.map Subtype.val_injective m
    have := h.degree_bound.trans t
    exact ⟨_,_,q,b,q.simple_path (ends := G.ends) (fun _ _ _ h => h) b,by omega⟩
  obtain ⟨x⟩ := G.vertices
  exact ⟨x,x,.nil x,List.nodup_singleton _,⟨List.nodup_nil,List.nodup_nil⟩,
    show k ≤ 0+1 by omega⟩

theorem HasChromaticNumber.longest [Fintype V] [Fintype E] (a : G.HasChromaticNumber k)
    {x y : V} {p : G.Walk x y} (b : p.Longest) : k ≤ p.length+1 := by
  obtain ⟨_,_,q,_,g,t⟩ := a.long_path
  exact t.trans (Nat.succ_le_succ (b.2 q g))

end Xu.UGraph
