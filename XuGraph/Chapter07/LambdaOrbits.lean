import XuGraph.Chapter07.LambdaFragments
import XuGraph.Chapter07.EdgeAtom
import XuGraph.Chapter07.ArcAction
import XuGraph.Chapter07.OrbitDegrees

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype E]

theorem move_out (s : D.Simple) (p : D.pointGroup) (A : Finset V) :
    D.outSize (A.map p.val.toEmbedding) = D.outSize A := by
  symm
  unfold outSize
  apply Fintype.sum_equiv (edgeAction s p)
  intro e
  have t : D.tail (edgeAction s p e) = p.val (D.tail e) :=
    congrArg Prod.fst (edgeAction_ends s p e)
  have h : D.head (edgeAction s p e) = p.val (D.head e) :=
    congrArg Prod.snd (edgeAction_ends s p e)
  have m (x : V) : p.val x ∈ A.map p.val.toEmbedding ↔ x ∈ A := mem_map' p.val.toEmbedding
  simp only [Leaves,t,h,mem_coe,m]

theorem PositiveLAtom.move (a : D.PositiveLAtom A) (s : D.Simple) (p : D.pointGroup) :
    D.PositiveLAtom (A.map p.val.toEmbedding) := by
  obtain ⟨⟨c,⟨⟨x,i⟩,⟨y,j⟩⟩,e⟩,k⟩ := a
  refine ⟨⟨c,⟨⟨_,mem_map_of_mem _ i⟩,⟨p.val.toEmbedding y,?_⟩⟩,
    (move_out s p A).trans e⟩,(card_map _).trans k⟩
  exact fun l => j ((mem_map' p.val.toEmbedding).mp l)

theorem NegativeLAtom.move (a : D.NegativeLAtom A) (s : D.Simple) (p : D.pointGroup) :
    D.NegativeLAtom (A.map p.val.toEmbedding) := by
  let q : D.reverse.pointGroup := ⟨p.val,fun x y => by
    rw [reverse_arc,reverse_arc];exact p.property y x⟩
  exact reverse_latom.mp ((reverse_latom.mpr a).move (D.reverse_simple s) q)

theorem PositiveLAtom.induced_strong (a : D.PositiveLAtom A) (h : (A : Set V).Nonempty) :
    (D.induce h).Strong := by
  apply (induce_strong_iff h).mpr
  intro C m l
  by_contra! n
  have w : D.outSize C ≤ D.outSize A := by
    unfold outSize
    apply sum_le_sum
    intro e _
    by_cases f : D.Leaves C e
    · have j : D.Leaves A e := ⟨l.1 f.1,fun k =>
        n _ f.1 _ (mem_sdiff.mpr ⟨k,f.2⟩) ⟨e,rfl⟩⟩
      rw [if_pos f,if_pos j]
    rw [if_neg f];exact Nat.zero_le _
  obtain ⟨x,i⟩ := m
  obtain ⟨y,j⟩ := a.1.2.1.2
  have k : y ∉ C := fun t => j (l.1 t)
  have g : D.LFragment C := .inl ⟨a.1.1,⟨⟨_,i⟩,⟨_,k⟩⟩,
    le_antisymm (w.trans a.1.2.2.le) (D.edge_le i k)⟩
  exact (card_lt_card l).not_ge (a.2.le.trans g.bound)

theorem LAtom.induced_strong (a : D.LAtom A) (h : (A : Set V).Nonempty) :
    (D.induce h).Strong := by
  rcases latom_sign.mp a with b|b
  · exact b.induced_strong h
  exact (D.induced_reverse h).mp ((reverse_latom.mpr b).induced_strong h)

variable [Fintype V]

theorem PositiveLAtom.partition (h : D.PositiveLAtom A) (s : D.Simple) (t : D.VertexTransitive) :
    OrbitPartition D.Arc D.PositiveLAtom D.lambdaNumber :=
  ⟨⟨A,h⟩,t,fun a => coe_nonempty.mp a.1.2.1.1,fun a => a.1.2.1.2,fun a => a.2,
    fun a => a.move s,fun a b => a.disjoint b⟩

theorem NegativeLAtom.partition (h : D.NegativeLAtom A) (s : D.Simple) (t : D.VertexTransitive) :
    OrbitPartition D.Arc D.NegativeLAtom D.lambdaNumber :=
  ⟨⟨A,h⟩,t,fun a => coe_nonempty.mp a.1.2.1.1,fun a => a.1.2.1.2,fun a => a.2,
    fun a => a.move s,fun a b => a.disjoint b⟩

theorem PositiveLAtom.decomposition (a : D.PositiveLAtom A) (t : D.VertexTransitive)
    (s : D.Simple) (i : (A : Set V).Nonempty) :
    (D.induce i).VertexTransitive ∧ 1 < (OrbitPartition.parts D.PositiveLAtom).card ∧
    (∀ x, ∃! B, D.PositiveLAtom B ∧ x ∈ B) ∧
    ∀ B, D.PositiveLAtom B → ∀ j : (B : Set V).Nonempty, (D.induce j).Isomorphic (D.induce i) :=
  let b := a.partition s t
  ⟨b.induced_transitive a i,b.many,b.incidence,fun _ c j => b.induced_iso s c a j i⟩

theorem NegativeLAtom.decomposition (a : D.NegativeLAtom A) (t : D.VertexTransitive)
    (s : D.Simple) (i : (A : Set V).Nonempty) :
    (D.induce i).VertexTransitive ∧ 1 < (OrbitPartition.parts D.NegativeLAtom).card ∧
    (∀ x, ∃! B, D.NegativeLAtom B ∧ x ∈ B) ∧
    ∀ B, D.NegativeLAtom B → ∀ j : (B : Set V).Nonempty, (D.induce j).Isomorphic (D.induce i) :=
  let b := a.partition s t
  ⟨b.induced_transitive a i,b.many,b.incidence,fun _ c j => b.induced_iso s c a j i⟩

end DGraph

end
end Xu
