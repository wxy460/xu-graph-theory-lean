import XuGraph.Chapter03.PermutationMinor
import XuGraph.Chapter03.FacialBasis
import XuGraph.Chapter01.LineGraph

namespace Xu.UGraph.Prism
open Finset
open scoped Classical
noncomputable section
variable {V E ι : Type*} {G : UGraph V E} {C : Finset E} {π : ↥C ↪ ↥C}
  {σ : Equiv.Perm V} [DecidableEq V] [DecidableEq E]

def square (G : UGraph V E) (π : ↥C ↪ ↥C) (e : ↥C) : Finset (Bool × E ⊕ V) :=
  {.inl (false,e.val),.inl (true,(π e).val),.inr (G.startAt e.val),.inr (G.finishAt e.val)}

omit [DecidableEq V] [DecidableEq E] in
theorem distinct (s : G.Simple) (e : E) : G.startAt e ≠ G.finishAt e :=
  distinct_adj s ⟨e,(G.at_pair e).symm⟩

theorem even_square (s : G.Simple) (m : (G.onEdges C).Preserves (G.onEdges C) σ.toEmbedding π)
    (e : ↥C) : (G.permutationGraph σ).EvenOn (square G π e) := by
  have f := m e
  change (G.ends e.val).map σ = G.ends (π e).val at f
  have n := distinct s e.val
  rintro ⟨b,x⟩
  cases b <;> simp [degreeOn,square,n,permutationGraph,← f,← G.at_pair e.val,multiplicity]

def rows (G : UGraph V E) (π : ↥C ↪ ↥C) (D : ι → Finset E) :
    Bool × ι ⊕ ↥C → Finset (Bool × E ⊕ V) :=
  Sum.elim (fun p => (D p.2).map (side p.1)) (square G π)

def select [Fintype ι] [DecidableEq ι] (L : Finset (Bool × ι)) (b : Bool) :=
  univ.filter fun i => (b,i) ∈ L

def takeEdge (π : ↥C ↪ ↥C) (b : Bool) : ↥C ↪ E :=
  (if b then π else Function.Embedding.refl _).trans (Function.Embedding.subtype _)

omit [DecidableEq V] in
theorem count_split {α β γ : Type*} [DecidableEq γ] (D : α ⊕ β → Finset γ)
    (S : Finset (α ⊕ β)) (e : γ) :
    occurrences D S e = occurrences (D ∘ Sum.inl) S.toLeft e +
      occurrences (D ∘ Sum.inr) S.toRight e := by
  simp only [occurrences,card_filter]
  conv_lhs => rw [← toLeft_disjSum_toRight (u := S),sum_disjSum]
  rfl

variable {D : ι → Finset E} {S : Finset (Bool × ι ⊕ ↥C)}

theorem spoke_count (s : G.Simple) (π : ↥C ↪ ↥C) (D : ι → Finset E)
    (S : Finset (Bool × ι ⊕ ↥C)) (v : V) :
    occurrences (rows G π D) S (.inr v) = G.degreeOn (S.toRight.map (.subtype _)) v := by
  rw [count_split,occurrences,occurrences,card_filter,card_filter,degreeOn,sum_map]
  have z : ∀ i : Bool × ι, Sum.inr v ∉ (rows G π D ∘ Sum.inl) i := by
    intro i
    simp [rows,side]
  simp only [if_neg (z _),sum_const_zero,zero_add]
  apply sum_congr rfl
  intro e _
  rw [G.mult_inc s.1]
  simp [rows,square,Inc,← G.at_pair e.val,eq_comm]

variable [Fintype ι] [DecidableEq ι]

theorem side_count (G : UGraph V E) (π : ↥C ↪ ↥C) (D : ι → Finset E)
    (S : Finset (Bool × ι ⊕ ↥C)) (b : Bool) (e : E) :
    occurrences (rows G π D) S (.inl (b,e)) =
      occurrences D (select S.toLeft b) e + (S.toRight.filter fun j => takeEdge π b j = e).card := by
  rw [count_split]
  congr 1
  · unfold occurrences
    apply card_bij (fun i _ => i.2)
    · rintro ⟨a,i⟩ h
      simp [rows,side] at h
      simp [select,← h.2.2,h.1,h.2.1]
    · rintro ⟨a,i⟩ h ⟨c,j⟩ k eq
      simp [rows,side] at h k
      exact Prod.ext (h.2.2.trans k.2.2.symm) eq
    intro i h
    simp [select] at h
    exact ⟨(b,i),by simp [rows,side,h],rfl⟩
  · unfold occurrences
    congr 1
    ext i
    cases b <;> simp [rows,square,takeEdge,eq_comm]

end
end Xu.UGraph.Prism
