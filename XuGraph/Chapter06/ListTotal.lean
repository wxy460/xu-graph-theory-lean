import XuGraph.Chapter06.ListNumbers
import XuGraph.Chapter06.TotalBipartite
import XuGraph.Chapter06.EdgeConventions
import XuGraph.Chapter01.MeanDistance
import XuGraph.Chapter05.SharpConnectivity

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open Finset

theorem Proper.list_total [Finite E] {u : V → Fin (k+2)}
    (p : G.Proper (k+2) u) (h : G.ListEdgeColorable k) :
    ∃ c, G.TotalColoring (k+2) u c := by
  have t (e : E) : ∃ x y, G.ends e = s(x,y) := by
    obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    exact ⟨x,y,a.symm⟩
  choose a b r using t
  let L (e : E) : Finset (Fin (k+2)) := univ \ {u (a e),u (b e)}
  have large (e : E) : k ≤ (L e).card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have v := card_le_two (a := u (a e)) (b := u (b e))
    omega
  obtain ⟨c,m,q⟩ := ListPaint.Choosable.palette h L large
  refine ⟨c,p,q,?_⟩
  intro e z i d
  have n := (mem_sdiff.mp (m e)).2
  rw [Inc,r,Sym2.mem_iff] at i
  rcases i with rfl|rfl <;> simp [d] at n

theorem Loopless.total_edge_list [Fintype V] [Fintype E] [DecidableEq V] (l : G.Loopless) :
    G.chiTotal ≤ G.chiListEdge + 2 := by
  have q := l.list_lower.trans l.list_upper
  have r := l.edge_lower.trans G.edge_list_lower
  obtain ⟨_,p⟩ := l.chi_le.mp (show G.chi ≤ G.chiListEdge + 2 by omega)
  exact (TotalColorable.bound ⟨_,Proper.list_total p G.edge_list_spec.1⟩)

def ListEdgeConjecture (G : UGraph V E) := G.Loopless → G.chiListEdge = G.chiEdge

theorem ListEdgeConjecture.total [Fintype V] [Fintype E] [DecidableEq V]
    (h : G.ListEdgeConjecture) (l : G.Loopless) : G.TotalIndexBound := by
  unfold TotalIndexBound
  rw [← h l]
  exact l.total_edge_list

theorem edge_list_zero [Finite E] (G : UGraph V E) : G.chiListEdge = 0 ↔ IsEmpty E := by
  refine ⟨fun e => G.edge_zero.mp (Nat.eq_zero_of_le_zero (G.edge_list_lower.trans_eq e)),?_⟩
  intro he
  exact Nat.eq_zero_of_le_zero (edge_list_le.mpr fun _ _ =>
    ⟨isEmptyElim,fun e => isEmptyElim e,fun e => isEmptyElim e⟩)

theorem edge_list_empty :
    let G := singletonGraph
    G.chiListEdge = 0 ∧ G.maxDegree = 0 ∧ G.chiEdge = 0 ∧
    ¬ G.chiListEdge + 1 ≤ 2 * G.maxDegree ∧ ¬ G.chiListEdge < 2 * G.chiEdge := by
  have d : singletonGraph.maxDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Loopless.edge_lower (G:=singletonGraph) single_complete.1.1.1).trans_eq
      single_complete.2.2)
  simp [singletonGraph.edge_list_zero.mpr (by infer_instance),d,single_complete.2.2]

theorem star_list (V : Type*) [Nonempty V] [Finite V] : (starGraph V).chiList = 2 := by
  let G := starGraph V
  have l : G.Loopless := (completeBipartite_simple _ _).1
  have r : G.chi = 2 := (chi_two.mpr ⟨inferInstance,biclique_parts Unit V⟩).unique
  refine le_antisymm (l.list_le.mpr ?_) (r ▸ l.list_lower)
  intro L t
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (L (.inl ())).card from lt_of_lt_of_le (by decide) (t _))
  have q (x : V) := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset ℕ).card < (L (.inr x)).card by
      rw [Finset.card_singleton]
      exact t _)
  choose c u v using q
  let p : Unit ⊕ V → ℕ := Sum.elim (fun _ => i) c
  refine ⟨p,?_,?_⟩
  · rintro (⟨⟩|x)
    · exact m
    exact u x
  rintro x y ⟨⟨⟨⟩,z⟩,e⟩
  change s(Sum.inl (),Sum.inr z) = s(x,y) at e
  have d : c z ≠ i := fun eq => v z (Finset.mem_singleton.mpr eq)
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.symm
  exact d

theorem star_total (n : ℕ) [NeZero n] (h : 2 ≤ n) :
    (starGraph (Fin n)).chiTotal = n+1 := by
  let G := starGraph (Fin n)
  have l : G.Loopless := (completeBipartite_simple _ _).1
  have b : n ≤ G.maxDegree := by
    simpa [G,starGraph,left_degree] using G.degree_top (.inl ())
  refine le_antisymm (TotalColorable.bound ?_) ((Nat.add_le_add_right b 1).trans l.total_lower)
  let u : Unit ⊕ Fin n → Fin (n+1) :=
    Sum.elim (fun _ => Fin.last n) (fun i => (if i = 0 then ⟨1,h⟩ else (0 : Fin n)).castSucc)
  let c (e : Unit × Fin n) := e.2.castSucc
  have q (i : Fin n) : u (.inl ()) ≠ u (.inr i) := (Fin.castSucc_ne_last _).symm
  refine ⟨u,c,?_,?_,?_⟩
  · rintro x y ⟨⟨⟨⟩,i⟩,e⟩
    change s(Sum.inl (),Sum.inr i) = s(x,y) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact q i
    exact (q i).symm
  · rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ a g
    exact a.1 (Prod.ext rfl (Fin.castSucc_injective _ g))
  rintro ⟨⟨⟩,i⟩ x a
  change x ∈ s(Sum.inl (),Sum.inr i) at a
  rcases Sym2.mem_iff.mp a with rfl|rfl
  · exact Fin.castSucc_ne_last _
  intro z
  have t : i = if i = 0 then ⟨1,h⟩ else 0 := Fin.castSucc_injective _ z
  split at t
  · rename_i e
    rw [e] at t
    exact Nat.zero_ne_one (congrArg Fin.val t)
  contradiction

theorem star_list_counterexample :
    let G := starGraph (Fin 4)
    G.Simple ∧ G.chiList = 2 ∧ G.chiTotal = 5 ∧ ¬ G.chiTotal ≤ G.chiList + 2 := by
  have u := star_total 4 (by decide)
  exact ⟨completeBipartite_simple _ _,star_list _,u,by rw [u,star_list];decide⟩

end Xu.UGraph
