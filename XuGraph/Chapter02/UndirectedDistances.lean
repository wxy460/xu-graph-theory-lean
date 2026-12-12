import XuGraph.Chapter02.DistanceTable
import XuGraph.Chapter01.Counting

namespace Xu
open Finset
variable {V E W : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E)

def paired : DGraph V (E × Bool) :=
  ⟨D.vertices,fun e => if e.2 then (D.ends e.1).swap else D.ends e.1⟩

theorem paired_arc {e : E} :
    D.underlying.ends e = s(x,y) ↔ ∃ b, D.paired.ends (e,b) = (x,y) := by
  change s(D.tail e,D.head e) = s(x,y) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨false,Prod.ext a b⟩
    exact ⟨true,Prod.ext b a⟩
  rintro ⟨b,h⟩
  cases b
  · exact .inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  exact .inr ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩

theorem paired_walk (p : D.Walk x y) :
    ∃ q : D.paired.DirectedWalk x y, q.edges.map Prod.fst = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | cons e a p ih =>
    obtain ⟨q,r⟩ := ih
    obtain ⟨b,s⟩ := D.paired_arc.mp a
    exact ⟨.cons (e,b) s q,congrArg (List.cons e) r⟩

theorem paired_project (p : D.paired.DirectedWalk x y) :
    ∃ q : D.Walk x y, q.edges = p.edges.map Prod.fst := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | cons e a p ih =>
    obtain ⟨q,r⟩ := ih
    exact ⟨.cons e.1 (D.paired_arc.mpr ⟨e.2,a⟩) q,congrArg (List.cons e.1) r⟩

theorem paired_connected (c : D.underlying.Connected) (x y : V) : D.paired.Reaches x y := by
  obtain ⟨p,_⟩ := (D.underlying.path_iff_reach x y).mpr (c x y)
  obtain ⟨q,_⟩ := D.paired_walk p
  exact q.reach

theorem paired_tree [Fintype V] [DecidableEq E] {F : Finset (E × Bool)}
    (t : D.paired.SpanningOutTree x F) : D.underlying.SpanningTree (F.image Prod.fst) := by
  let H := D.underlying.onEdges (F.image Prod.fst)
  have walk (v : V) : H.related.r x v :=
    Relation.ReflTransGen.mono (r := (D.paired.onEdges F).Arc) (p := H.Adj)
      (fun _ _ ⟨e,a⟩ => ⟨⟨e.val.1,mem_image_of_mem Prod.fst e.property⟩,
        D.paired_arc.mpr ⟨e.val.2,a⟩⟩) (t.2 v)
  exact D.underlying.small_span
    (fun u v => H.related.trans (H.related.symm (walk u)) (walk v))
    ((Nat.add_le_add_right card_image_le 1).trans_eq (D.paired.underlying.spanning_tree_size t.1))

end DGraph

variable [AddCommMonoid W] [LinearOrder W]

def UGraph.ShortestTree (G : UGraph V E) (w : E → W) (r : V) (F : Finset E) (d : V → W) :=
  G.SpanningTree F ∧ ∀ y, ∃ p : G.Walk r y, p.WeightedShortest w ∧
    (∀ a ∈ p.edges, a ∈ F) ∧ p.pathWeight w = d y

variable [Fintype V] [DecidableEq E] [IsOrderedCancelAddMonoid W]

theorem DGraph.forget_shortest (D : DGraph V E) (w : E → W) (pos : ∀ e, 0 ≤ w e)
    {F : Finset (E × Bool)} {d : V → W}
    (t : D.paired.ShortestOutTree (w ∘ Prod.fst) x F d) :
    D.underlying.ShortestTree w x (F.image Prod.fst) d := by
  refine ⟨D.paired_tree t.1,fun y => ?_⟩
  obtain ⟨p,b,m,eq⟩ := t.2 y
  obtain ⟨q,j⟩ := D.paired_project p
  have same : q.pathWeight w = d y := by
    rw [Chain.pathWeight,j,List.map_map]
    exact eq
  have le (u : D.Walk x y) : d y ≤ u.pathWeight w := by
    obtain ⟨z,h⟩ := D.paired_walk u
    rw [Chain.pathWeight,← h,List.map_map,← eq]
    exact b.2 z
  obtain ⟨z,s,_,h⟩ := q.erase_repetitions
  have l : z.pathWeight w ≤ q.pathWeight w := (h.map w).sum_le_sum (by
    intro a ma
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ma
    exact pos e)
  have exactWeight := (l.trans_eq same).antisymm (le z)
  refine ⟨z,⟨z.simple_path (ends := D.underlying.ends) (fun _ _ _ a => a) s,
    fun u => exactWeight.le.trans (le u)⟩,?_,exactWeight⟩
  intro e a
  have u := h.subset a
  rw [j] at u
  obtain ⟨f,mf,rfl⟩ := List.mem_map.mp u
  exact mem_image_of_mem _ (m _ mf)

theorem UGraph.shortest_tree_exists (G : UGraph V E) [Fintype E] (w : E → W)
    (pos : ∀ e, 0 ≤ w e) (r : V) (c : G.Connected) :
    ∃ F d, G.ShortestTree w r F d := by
  classical
  let D := G.orient (fun _ => false)
  have eq : D.underlying = G := G.orient_valid _
  have t := D.paired.dijkstra_correct (w ∘ Prod.fst) univ.toList r (by simp)
    (fun _ => pos _) (D.paired_connected (eq.symm ▸ c) r)
  exact ⟨_,_,eq ▸ D.forget_shortest w pos t⟩

end Xu
