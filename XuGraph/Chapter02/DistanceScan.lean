import XuGraph.Chapter02.Dijkstra

namespace Xu
open Finset
variable {V E W : Type*}

structure DistanceScan (V E W : Type*) where
  pending : List (V × Option (E × W))
  taken : List (E × W)

namespace DGraph
variable [DecidableEq V] (D : DGraph V E)

def indexArc (es : List E) (x y : V) :=
  es.find? fun a => decide (D.ends a = (x,y))

def ArcTable (A : V → V → Option E) :=
  ∀ x y a, A x y = some a ↔ D.ends a = (x,y)

theorem index_arc (es : List E) (all : ∀ e, e ∈ es) (h : D.Simple) :
    D.ArcTable (D.indexArc es) := by
  intro x y a
  unfold indexArc
  constructor
  · exact fun eq => of_decide_eq_true (List.find?_some (p := fun b => decide (D.ends b = (x,y))) eq)
  intro e
  cases q : es.find? (fun b => decide (D.ends b = (x,y))) with
  | none => exact ((List.find?_eq_none.mp q) a (all a) (decide_eq_true e)).elim
  | some b => exact congrArg some (h.2 ((show D.ends b = (x,y) from of_decide_eq_true (List.find?_some (p := fun i => decide (D.ends i = (x,y))) q)).trans e.symm))

variable [AddCommMonoid W] [LinearOrder W] (w : E → W) (A : V → V → Option E)

def scanRow (x : V) (d : W) (v : V) :=
  (A x v).map fun a => (a,d + w a)

def initialScan (vs : List V) (r : V) : DistanceScan V E W :=
  ⟨(vs.filter (· != r)).map fun v => (v,scanRow w A r 0 v),[]⟩

def scanChoice (t : DistanceScan V E W) :=
  (t.pending.filterMap Prod.snd).argmin Prod.snd

def scanCells (x : V) (d : W) (c : V × Option (E × W)) :=
  c.2.toList ++ (scanRow w A x d c.1).toList

def scanAdd (t : DistanceScan V E W) (p : E × W) : DistanceScan V E W :=
  ⟨(t.pending.filter (fun c => c.1 != D.head p.1)).map fun c =>
    (c.1,(scanCells w A (D.head p.1) p.2 c).argmin Prod.snd),p :: t.taken⟩

def scanRun (vs : List V) (r : V) : ℕ → DistanceScan V E W
  | 0 => initialScan w A vs r
  | n+1 =>
    let t := scanRun vs r n
    match scanChoice t with
    | none => t
    | some p => D.scanAdd w A t p

def Ready (s : DijkstraState V E W) (t : DistanceScan V E W) :=
  (∀ v ∉ s.tree.seen, ∃ o, (v,o) ∈ t.pending) ∧
  (∀ c ∈ t.pending, c.1 ∉ s.tree.seen ∧ ∀ p : E × W, c.2 = some p →
    D.head p.1 = c.1 ∧ D.tail p.1 ∈ s.tree.seen ∧ D.tentative w s p.1 = p.2) ∧
  (∀ e, D.Leaves s.tree.seen e → ∃ p : E × W,
    (D.head e,some p) ∈ t.pending ∧ p.2 ≤ D.tentative w s e)

variable {A} {s : DijkstraState V E W} {t : DistanceScan V E W}
  {r : V} {p : E × W}

omit [AddCommMonoid W] in
theorem cell_le (l : List (E × W)) (m : p ∈ l) :
    ∃ q : E × W, l.argmin Prod.snd = some q ∧ q.2 ≤ p.2 := by
  cases h : l.argmin Prod.snd with
  | none =>
    rw [List.argmin_eq_none] at h
    simp [h] at m
  | some q => exact ⟨q,rfl,List.le_of_mem_argmin m (Option.mem_def.mpr h)⟩

omit [DecidableEq V] [LinearOrder W] in
theorem scan_row (tab : D.ArcTable A) (x : V) (d : W) (v : V) (p : E × W) :
    scanRow w A x d v = some p ↔ D.tail p.1 = x ∧ D.head p.1 = v ∧ d + w p.1 = p.2 := by
  rw [scanRow,Option.map_eq_some_iff]
  constructor
  · rintro ⟨e,h,rfl⟩
    exact ⟨congrArg Prod.fst ((tab _ _ _).mp h),congrArg Prod.snd ((tab _ _ _).mp h),rfl⟩
  rintro ⟨u,v',e⟩
  exact ⟨_,(tab _ _ _).mpr (Prod.ext u v'),Prod.ext rfl e⟩

theorem ready_start [DecidableEq E] (tab : D.ArcTable A) (vs : List V) (h : ∀ v, v ∈ vs) :
    D.Ready w (D.dijkstra w [] r 0) (initialScan w A vs r) := by
  simp only [Ready,dijkstra,initialScan,mem_singleton,List.mem_map,List.mem_filter,
    h,true_and,bne_iff_ne,Prod.mk.injEq]
  refine ⟨fun v m => ⟨_,v,m,rfl,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,m,rfl⟩
    refine ⟨m,fun p b => ?_⟩
    obtain ⟨u,q,z⟩ := (D.scan_row w tab r 0 v p).mp b
    exact ⟨q,u,z⟩
  intro e b
  have u : D.tail e = r := mem_singleton.mp b.1
  have ne : D.head e ≠ r := fun m => b.2 (mem_singleton.mpr m)
  exact ⟨(e,0+w e),⟨_,ne,rfl,(D.scan_row w tab r 0 _ _).mpr ⟨u,rfl,rfl⟩⟩,le_rfl⟩

omit [DecidableEq V] in
theorem scan_minimum (h : D.Ready w s t) (pick : scanChoice t = some p) :
    D.Leaves s.tree.seen p.1 ∧ D.tentative w s p.1 = p.2 ∧
    ∀ e, D.Leaves s.tree.seen e → D.tentative w s p.1 ≤ D.tentative w s e := by
  have l := Option.mem_def.mpr pick
  obtain ⟨c,m,j⟩ := List.mem_filterMap.mp (List.argmin_mem l)
  obtain ⟨out,b⟩ := h.2.1 _ m
  obtain ⟨v,z,eq⟩ := b p j
  refine ⟨⟨z,fun u => out (v ▸ u)⟩,eq,fun e a => ?_⟩
  obtain ⟨q,f,u⟩ := h.2.2 _ a
  rw [eq]
  have mq : q ∈ t.pending.filterMap Prod.snd := List.mem_filterMap.mpr ⟨_,f,rfl⟩
  exact (List.le_of_mem_argmin mq l).trans u

end DGraph
end Xu
