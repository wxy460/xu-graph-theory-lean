import XuGraph.Chapter06.Heawood
import XuGraph.Chapter06.Soifer
import XuGraph.Chapter06.Fritsch

namespace Xu.KempeAudit
open UGraph
variable {V E : Type} [Nonempty V] [DecidableEq V] (D : Trial V E)

namespace Trial

def blocked (f : V → Fin 4) := ∀ i, ∃ x, D.G.Adj D.u x ∧ f x = i

omit [DecidableEq V] in
theorem full (h : D.Ring) {f : V → Fin 4} (i : ∀ t, t ∈ D.neighbors.map f) : D.blocked f := by
  intro t
  obtain ⟨x,n,rfl⟩ := List.mem_map.mp (i t)
  exact ⟨x,(D.ring_neighbors h x).mpr n,rfl⟩

def finish (v : V) : Fin 4 := if v = D.u then 1 else D.second v

theorem finish_ok (g : Grid.test D.edges D.points) (h : D.Ring) (p : D.Obstruction)
    (a : 1 ∉ D.neighbors.map D.second) : D.G.Proper 4 D.finish := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := p
  have w {x} (n : D.G.Adj D.u x) : D.second x ≠ 1 := fun v =>
    a (List.mem_map.mpr ⟨_,(D.ring_neighbors h x).mp n,v⟩)
  intro x y e
  unfold finish
  split <;> rename_i tx <;> split <;> rename_i ty
  · exact (Loopless.ne (Grid.simple g).1 e (tx.trans ty.symm)).elim
  · exact (w (tx ▸ e)).symm
  · exact w (D.G.adj_symm (ty ▸ e))
  exact q x tx y ty e

theorem no_single (h : D.Ring) (k : D.Chains) (t :
    (∀ i, i ∈ D.neighbors.map (change D.edges D.initial D.b D.r D.br)) ∧
    (∀ i, i ∈ D.neighbors.map (change D.edges D.initial D.b D.s D.bs))) :
    D.blocked (D.G.interchange D.u D.initial D.b D.r) ∧
    D.blocked (D.G.interchange D.u D.initial D.b D.s) := by
  unfold G
  rw [← is_swap _ _ _ _ _ k.1,← is_swap _ _ _ _ _ k.2.2.1]
  exact ⟨D.full h t.1,D.full h t.2⟩

end Trial

omit [DecidableEq V] in
theorem separate (D : Trial V E) (a : D.Obstruction) :
    D.G.ProperOn {D.u}ᶜ D.second ∧ ¬D.G.ProperOn {D.u}ᶜ D.both := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_,q,_⟩ := a
  exact ⟨q,h⟩

theorem Soifer.success : Soifer.trial.G.Proper 4 Soifer.trial.finish := by
  apply Soifer.trial.finish_ok Soifer.geometry Soifer.neighbors Soifer.failure
  rw [Soifer.recompute];decide

theorem Fritsch.success : Fritsch.trial.G.Proper 4 Fritsch.trial.finish := by
  apply Fritsch.trial.finish_ok Fritsch.geometry Fritsch.neighbors Fritsch.failure
  rw [Fritsch.recompute];decide

theorem Heawood.blocked : Heawood.trial.blocked Heawood.trial.second := by
  apply Heawood.trial.full Heawood.neighbors
  rw [Heawood.recompute];decide

namespace Soifer

theorem blocked_swaps :
    trial.blocked (trial.G.interchange trial.u trial.initial trial.b trial.r) ∧
    trial.blocked (trial.G.interchange trial.u trial.initial trial.b trial.s) :=
  trial.no_single neighbors chains (by decide +kernel)

end Soifer

namespace Heawood

theorem blocked_swaps :
    trial.blocked (trial.G.interchange trial.u trial.initial trial.b trial.r) ∧
    trial.blocked (trial.G.interchange trial.u trial.initial trial.b trial.s) :=
  trial.no_single neighbors chains (by decide +kernel)

end Heawood

namespace Fritsch

theorem blocked_swaps :
    trial.blocked (trial.G.interchange trial.u trial.initial trial.b trial.r) ∧
    trial.blocked (trial.G.interchange trial.u trial.initial trial.b trial.s) :=
  trial.no_single neighbors chains (by decide +kernel)

end Fritsch

end Xu.KempeAudit
