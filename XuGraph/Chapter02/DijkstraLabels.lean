import XuGraph.Chapter02.ShortestTrees

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [AddCommMonoid W] [LinearOrder W]
  (D : DGraph V E) (w : E → W) (es : List E) (s : DijkstraState V E W)
  {a : E} {v : V}

def intoList (S : Finset V) (v : V) :=
  es.filter fun e => decide (D.tail e ∈ S ∧ D.head e = v)

def bestInto (S : Finset V) (v : V) : WithTop W :=
  match (D.intoList es S v).argmin (D.tentative w s) with
  | none => ⊤
  | some e => ↑(D.tentative w s e)

def relaxed (v : V) : WithTop W :=
  if v ∈ s.tree.seen then ↑(s.dist v) else D.bestInto w es s s.tree.seen v

theorem le_best (all : ∀ e, e ∈ es) (S : Finset V) (z : WithTop W) :
    z ≤ D.bestInto w es s S v ↔
      ∀ e, D.tail e ∈ S → D.head e = v → z ≤ ↑(D.tentative w s e) := by
  have mem (e) : e ∈ D.intoList es S v ↔ D.tail e ∈ S ∧ D.head e = v := by
    simp [intoList,all]
  unfold bestInto
  cases h : (D.intoList es S v).argmin (D.tentative w s) with
  | none =>
    rw [List.argmin_eq_none] at h
    refine iff_of_true le_top (fun e m c => ?_)
    have b := (mem e).mpr ⟨m,c⟩
    simp [h] at b
  | some e =>
    have t := Option.mem_def.mpr h
    obtain ⟨m,c⟩ := (mem e).mp (List.argmin_mem t)
    exact ⟨fun p i f g => p.trans
      (WithTop.coe_le_coe.mpr (List.le_of_mem_argmin ((mem i).mpr ⟨f,g⟩) t)),fun u => u e m c⟩

theorem relaxed_minimum (all : ∀ e, e ∈ es) (h : D.shortestPick w es s = some a) :
    D.relaxed w es s (D.head a) = ↑(s.dist (D.tail a) + w a) ∧
      ∀ x ∉ s.tree.seen, D.relaxed w es s (D.head a) ≤ D.relaxed w es s x := by
  obtain ⟨m,l⟩ := D.shortest_pick w es all h
  have b (x) (z : x ∉ s.tree.seen) :
      ↑(D.tentative w s a) ≤ D.relaxed w es s x := by
    rw [relaxed,if_neg z,D.le_best w es s all]
    exact fun e t eq => WithTop.coe_le_coe.mpr (l e ⟨t,eq.symm ▸ z⟩)
  have le : D.relaxed w es s (D.head a) ≤ ↑(D.tentative w s a) := by
    rw [relaxed,if_neg (show D.head a ∉ s.tree.seen from m.2)]
    exact (D.le_best w es s all _ _).mp le_rfl a m.1 rfl
  exact ⟨le.antisymm (b _ m.2),fun x t => le.trans (b x t)⟩

variable [DecidableEq E]

theorem dijkstra_relax (all : ∀ e, e ∈ es) (h : D.shortestPick w es s = some a)
    (m : v ∉ (D.shortestAdd w s a).tree.seen) :
    D.relaxed w es (D.shortestAdd w s a) v =
      min (D.relaxed w es s v)
        (D.bestInto w es (D.shortestAdd w s a) {D.head a} v) := by
  have nz : D.head a ∉ s.tree.seen := (D.shortest_pick w es all h).1.2
  have z : v ∉ s.tree.seen := fun b => m (mem_insert_of_mem b)
  have same (e) (t : D.tail e ∈ s.tree.seen) :
      D.tentative w (D.shortestAdd w s a) e = D.tentative w s e := by
    have ne : D.tail e ≠ D.head a := fun l => nz (l ▸ t)
    simp [tentative,shortestAdd,ne]
  rw [relaxed,if_neg m,relaxed,if_neg z]
  apply eq_of_forall_le_iff
  intro b
  rw [le_min_iff,D.le_best w es _ all,D.le_best w es _ all,D.le_best w es _ all]
  constructor
  · intro f
    refine ⟨fun e t q => ?_,fun e t q => f _ (mem_insert.mpr (Or.inl (mem_singleton.mp t))) q⟩
    rw [← same e t]
    exact f _ (mem_insert_of_mem t) q
  rintro ⟨f,g⟩ e t q
  rcases mem_insert.mp t with p|p
  · exact g _ (mem_singleton.mpr p) q
  rw [same e p]
  exact f _ p q

def mooreLabels (r : V) (k : ℕ) (v : V) : WithTop W :=
  match k with
  | 0 => if v = r then 0 else ⊤
  | n+1 => D.relaxed w es (D.dijkstra w es r n) v

end Xu.DGraph
