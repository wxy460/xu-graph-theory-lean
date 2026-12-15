import XuGraph.Chapter06.LowTriangles
import XuGraph.Chapter06.EdgeRegular

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

namespace SplitSeven

abbrev Node := Fin 9
abbrev Side := Fin 3
abbrev Link := Fin 29

def core : Fin 21 → Node × Node :=
  ([(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)] : List (Node × Node)).get

def side (i : Side) (v : Node) : Node := if v.val ≤ i.val then 7 else 8

def edge (i : Side) (e : Link) : Node × Node :=
  if e = 0 then (7,8) else if h : e.val < 8 then
    let x : Node := ⟨e.val-1,by omega⟩
    (x,side i x)
  else core ⟨e.val-8,by omega⟩

def graph (i : Side) : UGraph Node Link :=
  ⟨inferInstance,fun e => s((edge i e).1,(edge i e).2)⟩

def touches (i : Side) (x : Node) (e : Link) : Bool :=
  (edge i e).1 == x || (edge i e).2 == x

def around (i : Side) (x : Node) : List Link :=
  (List.finRange 29).filter (touches i x)

def rank (i : Side) (x : Node) : ℕ :=
  if x = 7 then i.val + 2 else if x = 8 then 7 - i.val else 7

def turn (i : Side) (d : Link) : Node :=
  if side i (edge i d).1 = side i (edge i d).2 then
    (if side i (edge i d).1 = 7 then 6 else 0)
  else if (edge i d).1 = 0 then (if (edge i d).2 = 1 then 2 else 1) else 0

def start (i : Side) (d : Link) : Node :=
  if side i (edge i d).1 = side i (turn i d) then (edge i d).2 else (edge i d).1

def finish (i : Side) (d : Link) : Node :=
  if side i (edge i d).1 = side i (turn i d) then (edge i d).1 else (edge i d).2

def number (i : Side) (d : Link) (x : Node) : ℕ :=
  if d.val < 8 then x.val else
  if x = start i d then 0 else if x = turn i d then 1 else if x = finish i d then 2
  else 3 + (([start i d, turn i d, finish i d].filter (fun z => x ≤ z)).length + x.val - 3)

def color (i : Side) (d e : Link) : Fin 7 :=
  let (x,y) := edge i e
  let t := number i d
  let n := if e = 0 then (if d.val < 8 then 2 * t (edge i d).1 else 0) else
    if e.val < 8 then (if d.val ≥ 8 && x == start i d then 2 else 2*t x)
    else t x + t y
  ⟨n%7,by omega⟩

def showColor (i : Side) (d e : Link) : ℕ := if d = e then 0 else (color i d e).val+1

theorem simple (i : Side) : (graph i).Simple := by
  revert i
  unfold Simple Loop Function.Injective
  decide +kernel

theorem incident (i : Side) (x : Node) (e : Link) :
    e ∈ around i x ↔ (graph i).Inc e x := by
  change _ ↔ x ∈ s((edge i e).1,(edge i e).2)
  rw [around,List.mem_filter,Sym2.mem_iff,and_iff_right (List.mem_finRange _)]
  simp only [touches,Bool.or_eq_true,beq_iff_eq]
  exact or_congr eq_comm eq_comm

theorem degree (i : Side) (x : Node) : (graph i).degree x = rank i x := by
  have hv : ∀ i x, (around i x).length = rank i x := by decide +kernel
  have h : (graph i).incidentEdges x = (around i x).toFinset := by
    ext j
    rw [List.mem_toFinset,incident]
    simp [incidentEdges]
  rw [← (graph i).incident_card (simple i).1,h,List.toFinset_card_of_nodup, hv]
  exact (List.nodup_finRange _).filter _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem table :
    ∀ i d x, ((around i x).map (showColor i d)).Nodup := by decide +kernel

theorem deleted (i : Side) (d : Link) : ((graph i).deletedEdge d).EdgeColoring 7
    (fun e => color i d e.val) := by
  rintro e f ⟨p,x,a,b⟩ eq
  apply p
  refine Subtype.ext (List.inj_on_of_nodup_map (table i d x)
    ((incident i x _).mpr a) ((incident i x _).mpr b) ?_)
  simp only [showColor,if_neg (Ne.symm e.property),if_neg (Ne.symm f.property),eq]

theorem packed [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple)
    (lower : k * (G.order/2) < G.size) (d : ∀ x, G.degree x ≤ k)
    (drops : ∀ e, (G.deletedEdge e).EdgeColorable k) : G.EdgeTight k := by
  have ub : G.maxDegree ≤ k :=
    sup'_le (univ_nonempty_iff.mpr G.vertices) G.degree fun x _ => d x
  have v := (vizing s).2
  have t : k < G.chiEdge := by
    by_contra! h
    obtain ⟨_,p⟩ := chiEdge_le.mp h
    exact lower.not_ge (p.volume s.1)
  refine ⟨s,ub,by omega,fun e => le_antisymm (chiEdge_le.mpr (drops e)) ?_⟩
  have r := G.deleted_lower e
  omega

theorem tight (i : Side) : (graph i).EdgeTight 7 := by
  refine packed (simple i) ?_ (fun x => ?_) fun e => ⟨_,deleted i e⟩
  · simp only [size,order,Link,Node,Fintype.card_fin]
    decide
  rw [degree]
  unfold rank
  split_ifs <;> omega

end SplitSeven

end Xu.UGraph
