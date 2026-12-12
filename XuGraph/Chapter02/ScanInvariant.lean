import XuGraph.Chapter02.DistanceScan

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [AddCommMonoid W] [LinearOrder W]
  (D : DGraph V E) (w : E → W) {A : V → V → Option E}
  {s : DijkstraState V E W} {t : DistanceScan V E W} {p : E × W}

theorem ready_step (tab : D.ArcTable A) (h : D.Ready w s t) (pick : scanChoice t = some p) :
    D.Ready w (D.shortestAdd w s p.1) (D.scanAdd w A t p) := by
  obtain ⟨m,eq,_⟩ := D.scan_minimum w h pick
  let x := D.head p.1
  let u := D.shortestAdd w s p.1
  have nz : x ∉ s.tree.seen := m.2
  have fixed (e) (a : D.tail e ∈ s.tree.seen) :
      D.tentative w u e = D.tentative w s e := by
    have ne : D.tail e ≠ D.head p.1 := fun l => nz (show D.head p.1 ∈ s.tree.seen from l ▸ a)
    simp [u,tentative,shortestAdd,ne]
  have added (e) (a : D.tail e = x) : D.tentative w u e = p.2 + w e := by
    simp [u,tentative,shortestAdd,a,x,← eq]
  have enter (c : V × Option (E × W)) (z : c.1 ≠ x) (a : c ∈ t.pending) :
      (c.1,(scanCells w A x p.2 c).argmin Prod.snd) ∈ (D.scanAdd w A t p).pending :=
    List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨a,bne_iff_ne.mpr z⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro v b
    obtain ⟨z,mv⟩ := not_or.mp (mt mem_insert.mpr b)
    obtain ⟨o,a⟩ := h.1 v mv
    exact ⟨_,enter _ z a⟩
  · intro c mc
    obtain ⟨j,g,rfl⟩ := List.mem_map.mp mc
    obtain ⟨mj,r⟩ := List.mem_filter.mp g
    obtain ⟨out,l⟩ := h.2.1 _ mj
    refine ⟨fun b => (mem_insert.mp b).elim (bne_iff_ne.mp r) out,fun q v => ?_⟩
    have c : q ∈ scanCells w A x p.2 j := List.argmin_mem (Option.mem_def.mpr v)
    rcases List.mem_append.mp c with old|new
    · obtain ⟨a,b,f⟩ := l q (Option.mem_toList.mp old)
      exact ⟨a,mem_insert_of_mem b,(fixed q.1 b).trans f⟩
    obtain ⟨a,b,f⟩ := (D.scan_row w tab x p.2 j.1 q).mp (Option.mem_toList.mp new)
    exact ⟨b,mem_insert.mpr (Or.inl a),(added q.1 a).trans f⟩
  intro e b
  have out : D.head e ∉ insert x s.tree.seen := b.2
  obtain ⟨z,mv⟩ := not_or.mp (mt mem_insert.mpr out)
  rcases mem_insert.mp b.1 with a|a
  · obtain ⟨o,r⟩ := h.1 _ mv
    let c := (D.head e,o)
    have l : (e,p.2+w e) ∈ scanCells w A x p.2 c := List.mem_append.mpr (Or.inr
      (Option.mem_toList.mpr ((D.scan_row w tab x p.2 _ _).mpr ⟨a,rfl,rfl⟩)))
    obtain ⟨q,same,le⟩ := cell_le _ l
    exact ⟨q,same ▸ enter c z r,le.trans_eq (added e a).symm⟩
  obtain ⟨q,r,le⟩ := h.2.2 e ⟨a,mv⟩
  let c := (D.head e,some q)
  have l : q ∈ scanCells w A x p.2 c := List.mem_append.mpr (Or.inl (Option.mem_toList.mpr rfl))
  obtain ⟨b,same,bound⟩ := cell_le _ l
  exact ⟨b,same ▸ enter c z r,bound.trans (le.trans_eq (fixed e a).symm)⟩

omit [DecidableEq V] [DecidableEq E] in
theorem scan_done (h : D.Ready w s t) (noneLeft : scanChoice t = none) :
    ∀ e, ¬ D.Leaves s.tree.seen e := by
  rw [scanChoice,List.argmin_eq_none] at noneLeft
  intro e b
  obtain ⟨q,r,_⟩ := h.2.2 _ b
  have m : q ∈ t.pending.filterMap Prod.snd := List.mem_filterMap.mpr ⟨_,r,rfl⟩
  simp [noneLeft] at m

end Xu.DGraph
