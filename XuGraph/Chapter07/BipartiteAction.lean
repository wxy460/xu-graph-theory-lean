import XuGraph.Chapter07.Semisymmetry
import XuGraph.Chapter01.GirthFour

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def diagram (R : V → W → Prop) [Nonempty V] : UGraph (V ⊕ W) {p : V × W // R p.1 p.2} :=
  ⟨inferInstance,fun a => s(inl a.val.1,inr a.val.2)⟩

def Iso (R : V → W → Prop) (p : Equiv.Perm V) (q : Equiv.Perm W) :=
  ∀ v w, R v w ↔ R (p v) (q w)

def Transitive (R : V → W → Prop) :=
  ∀ v w v' w', R v w → R v' w' →
    ∃ (p : Equiv.Perm V) (q : Equiv.Perm W), Iso R p q ∧ p v = v' ∧ q w = w'

variable [Nonempty V]

theorem simple (R : V → W → Prop) : (diagram R).Simple := by
  refine ⟨fun a h => ?_,fun a b h => ?_⟩
  · exact Sum.inl_ne_inr (Sym2.mk_isDiag_iff.mp h)
  simp [diagram] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem lr (R : V → W → Prop) (v : V) (w : W) :
    (diagram R).Adj (inl v) (inr w) ↔ R v w := by
  refine ⟨?_,fun h => ⟨⟨(v,w),h⟩,rfl⟩⟩
  rintro ⟨a,h⟩
  simp [diagram] at h
  rw [← h.1,← h.2]
  exact a.property

theorem rl (R : V → W → Prop) (v : V) (w : W) :
    (diagram R).Adj (inr w) (inl v) ↔ R v w :=
  (show _ ↔ (diagram R).Adj (inl v) (inr w) from
    ⟨(diagram R).adj_symm,(diagram R).adj_symm⟩).trans (lr _ _ _)

theorem ll (R : V → W → Prop) (v u : V) : ¬(diagram R).Adj (inl v) (inl u) := by
  rintro ⟨a,h⟩;simp [diagram] at h

theorem rr (R : V → W → Prop) (w u : W) : ¬(diagram R).Adj (inr w) (inr u) := by
  rintro ⟨a,h⟩;simp [diagram] at h

theorem bipartite (R : V → W → Prop) [Nonempty W] : (diagram R).Bipartite := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  refine ⟨Sum.isLeft,?_,?_⟩
  · rintro (_|_)
    · exact ⟨inr w,rfl⟩
    exact ⟨inl v,rfl⟩
  rintro (x|x) (y|y) <;> simp [ll,rr]

theorem Iso.action {p : Equiv.Perm V} {q : Equiv.Perm W} (h : Iso R p q) :
    Equiv.sumCongr p q ∈ (diagram R).pointGroup := by
  rintro (x|x) (y|y) <;> simp [lr,ll,rr,rl] <;> exact h _ _

theorem Transitive.edge (h : Transitive R) : (diagram R).EdgeTransitive := by
  rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  obtain ⟨p,q,t,rfl,rfl⟩ := h a b c d i j
  exact ⟨⟨_,t.action⟩,rfl⟩

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableRel R]

theorem left (v : V) : (diagram R).degree (inl v) = #{w | R v w} := by
  rw [UGraph.degree_eq_row (simple R),countRow,card_filter,card_filter,Fintype.sum_sum_type]
  simp [lr,ll]

theorem right (w : W) : (diagram R).degree (inr w) = #{v | R v w} := by
  rw [UGraph.degree_eq_row (simple R),countRow,card_filter,card_filter,Fintype.sum_sum_type]
  simp [rl,rr]

theorem regular (l : ∀ v, #{w | R v w} = k) (r : ∀ w, #{v | R v w} = k) :
    (diagram R).Regular k := by
  rintro (v|w)
  · exact (left v).trans (l v)
  exact (right w).trans (r w)

end Flags

end
end Xu
