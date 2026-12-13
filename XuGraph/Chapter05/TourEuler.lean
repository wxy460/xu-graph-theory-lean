import XuGraph.Chapter05.TourPairing
import XuGraph.Chapter01.EulerCriteria

namespace Xu.Salesman
open Finset

variable {V E F W : Type*} {G : UGraph V E} {H : UGraph V F} {d : V → V → W}
    {w : E → W} {u : F → W} {x : V} {T : Finset E} {M : List (V × V)} {s : Finset V}

def merge (G : UGraph V E) (H : UGraph V F) : UGraph V (E ⊕ F) :=
  ⟨G.vertices,Sum.elim G.ends H.ends⟩

theorem merge_connected (a : G.Connected) (H : UGraph V F) : (merge G H).Connected := by
  intro x y
  apply Relation.ReflTransGen.mono _ (a x y)
  rintro i j ⟨e,t⟩
  exact ⟨Sum.inl e,t⟩

def pairGraph (v : Nonempty V) (M : List (V × V)) : UGraph V (Fin M.length) :=
  ⟨v,fun i => s((M.get i).1,(M.get i).2)⟩

def pairWeight (d : V → V → W) (M : List (V × V)) (i : Fin M.length) :=
  d (M.get i).1 (M.get i).2

theorem pair_sum [AddCommMonoid W] (d : V → V → W) (M : List (V × V)) :
    ∑ i, pairWeight d M i = pairCost d M := by
  change ∑ j, ((fun e : V × V => d e.1 e.2) ∘ M.get) j = _
  rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get]
  rfl

theorem merge_degree [Fintype E] [Fintype F] [DecidableEq V] (G : UGraph V E) (H : UGraph V F)
    (v : V) : (merge G H).degree v = G.degree v + H.degree v :=
  Fintype.sum_sum_type _

theorem pair_degree [DecidableEq V] (v : Nonempty V) (M : List (V × V)) (i : V) :
    (pairGraph v M).degree i = (endpoints M).count i := by
  let f : V × V → ℕ := fun p => UGraph.multiplicity i s(p.1,p.2)
  have h : (pairGraph v M).degree i = (M.map f).sum := by
    change ∑ j, (f ∘ M.get) j = _
    rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get]
  rw [h]
  clear h
  induction M with
  | nil => rfl
  | cons p M ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change f p + _ = List.count i (p.1 :: p.2 :: endpoints M)
    simp only [f,UGraph.multiplicity,Sym2.lift_mk,List.count_cons,beq_iff_eq]
    omega

def oddSet [Fintype V] [DecidableEq V] (G : UGraph V E) (T : Finset E) :=
  univ.filter fun v => Odd ((G.onEdges T).degree v)

theorem even_set [Fintype V] [DecidableEq V] (G : UGraph V E) (T : Finset E) :
    Even (oddSet G T).card := (G.onEdges T).even_odd_degree_count

def augment (G : UGraph V E) (T : Finset E) (M : List (V × V)) :=
  merge (G.onEdges T) (pairGraph G.vertices M)

theorem augment_euler [Fintype V] [DecidableEq V] (h : G.SpanningTree T)
    (p : Pairs (oddSet G T) M) : (augment G T M).Eulerian := by
  refine (UGraph.euler_iff _).mpr ⟨merge_connected h.1 _,fun v => ?_⟩
  rw [augment,merge_degree,pair_degree,p.count]
  simp only [oddSet,mem_filter,mem_univ,true_and]
  split
  · exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ‹_›)
  · rw [add_zero]
    exact Nat.not_odd_iff_even.mp ‹_›

theorem double_euler [Fintype E] [DecidableEq V] (h : G.Connected) :
    (merge G G).Eulerian := by
  refine (UGraph.euler_iff _).mpr ⟨merge_connected h _,fun v => ?_⟩
  rw [merge_degree]
  exact ⟨_,rfl⟩

theorem merge_represents (r : Represents G w d) (t : Represents H u d) :
    Represents (merge G H) (Sum.elim w u) d := by
  rintro (e|e) i j a
  · exact r e i j a
  exact t e i j a

theorem on_represents (r : Represents G w d) (T : Finset E) :
    Represents (G.onEdges T) (fun i => w i.val) d :=
  fun e a b h => r e.val a b h

theorem pair_represents (sym : ∀ i j, d i j = d j i) (v : Nonempty V) (M : List (V × V)) :
    Represents (pairGraph v M) (pairWeight d M) d := by
  intro i a b h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact sym _ _

variable [AddCommMonoid W]

theorem euler_cost [Fintype E] {p : G.Walk x x} (h : p.Euler) (w : E → W) :
    p.pathWeight w = ∑ e, w e := by
  classical
  have a : p.edges.toFinset = univ := eq_univ_of_forall fun e => List.mem_toFinset.mpr (h.2.1 e)
  rw [Chain.pathWeight,← List.sum_toFinset w h.1,a]

theorem merge_cost [Fintype E] [Fintype F] {p : (merge G H).Walk x x} (h : p.Euler)
    (w : E → W) (u : F → W) :
    p.pathWeight (Sum.elim w u) = (∑ e, w e) + ∑ f, u f := by
  rw [euler_cost (G := merge G H) h,Fintype.sum_sum_type]
  rfl

theorem augment_cost {p : (augment G T M).Walk x x} (h : p.Euler) (w : E → W) (d : V → V → W) :
    p.pathWeight (Sum.elim (fun e : T => w e.val) (pairWeight d M)) = T.sum w + pairCost d M := by
  refine (merge_cost (G := G.onEdges T) (H := pairGraph G.vertices M) h
    (fun e : T => w e.val) (pairWeight d M)).trans ?_
  rw [sum_coe_sort,pair_sum]

end Xu.Salesman
