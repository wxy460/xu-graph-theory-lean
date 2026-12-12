import XuGraph.Chapter02.BondSides

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E)

theorem simple_restrict (s : G.Simple) (H : Subgraph G.Inc) : (G.restrict H).Simple := by
  constructor
  · intro e loop
    apply s.1 e.val
    rw [Loop,← G.restrict_ends H e]
    exact Sym2.IsDiag.map loop
  intro e f eq
  apply Subtype.ext
  apply s.2
  rw [← G.restrict_ends H e,← G.restrict_ends H f,eq]

variable [Fintype E]

noncomputable def internalEdges (S : Finset V) : Finset E := by
  classical
  exact univ.filter fun e => ∀ x, G.Inc e x → x ∈ S

theorem internal_ends {e : E} {x y : V} (S : Finset V) (a : G.ends e = s(x,y)) :
    e ∈ G.internalEdges S ↔ x ∈ S ∧ y ∈ S := by
  simp [internalEdges,Inc,a,Sym2.mem_iff,or_imp,forall_and]

theorem internal_size (S : Finset V) (ne : S.Nonempty) (s : G.Simple) :
    2 * (G.internalEdges S).card ≤ S.card * (S.card - 1) := by
  classical
  let H := Subgraph.induced G.Inc (↑S) ne
  have eq : H.edges = ↑(G.internalEdges S) := by
    ext e
    simp [H,Subgraph.induced,internalEdges]
  letI : Fintype H.verts := (inferInstance : Fintype ↥S)
  letI := Fintype.ofFinite H.edges
  have count : Fintype.card H.edges = (G.internalEdges S).card := by
    rw [← Nat.card_eq_fintype_card,eq,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have n : Fintype.card H.verts = S.card := by
    rw [← Nat.card_eq_fintype_card,show H.verts = ↑S from rfl,Nat.card_coe_set_eq,
      Set.ncard_coe_finset]
  have bound := (G.restrict H).size_bound (G.simple_restrict s H)
  rw [size,order,count,n] at bound
  omega

variable [DecidableEq V]

theorem cut_degree_sum (S : Finset V) :
    ∑ x ∈ S, G.degree x = (G.cutFin S).card + 2 * (G.internalEdges S).card := by
  classical
  have step (e) : (∑ x ∈ S, multiplicity x (G.ends e)) =
      (if e ∈ G.cutFin S then 1 else 0) + 2 * (if e ∈ G.internalEdges S then 1 else 0) := by
    obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = G.ends e at a
    simp only [G.mem_cutFin,G.sides a.symm,G.internal_ends S a.symm,mem_coe]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [← a,multiplicity,sum_add_distrib,hx,hy]
  unfold degree
  rw [sum_comm]
  simp_rw [step]
  rw [sum_add_distrib,← mul_sum]
  simp

theorem small_cut_side [Fintype V] (s : G.Simple) (S : Finset V) (ne : S.Nonempty)
    (lt : (G.cutFin S).card < G.minDegree) : G.minDegree < S.card := by
  have le : S.card * G.minDegree ≤ ∑ x ∈ S, G.degree x :=
    card_nsmul_le_sum S _ _ fun x _ => inf'_le G.degree (mem_univ x)
  rw [G.cut_degree_sum S] at le
  have size := G.internal_size S ne s
  by_contra! small
  have m := Nat.mul_le_mul_left (S.card - 1) small
  rw [Nat.mul_comm (S.card-1) S.card,Nat.sub_mul,one_mul] at m
  have lower := Nat.le_mul_of_pos_left G.minDegree (card_pos.mpr ne)
  omega

end Xu.UGraph
