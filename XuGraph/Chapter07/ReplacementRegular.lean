import XuGraph.Chapter07.ReplacementPorts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

def indexed (f : ∀ x, {a // G.symmetric.tail a = x} ≃ W) : Ports G W where
  pos := (Equiv.sigmaFiberEquiv G.symmetric.tail).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd V W))
  first _ := rfl

variable [Fintype V] [Fintype E] [Fintype W] [DecidableEq V]

theorem regular (P : Ports G W) : G.Regular (Fintype.card W) := by
  intro x
  rw [← (G.symmetric_degrees x).1,DGraph.outDegree]
  simp_rw [← P.first]
  rw [P.pos.sum_comp (fun a => if a.1 = x then 1 else 0)]
  rw [Fintype.sum_prod_type,sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  simp

theorem ports_iff : Nonempty (Ports G W) ↔ G.Regular (Fintype.card W) := by
  constructor
  · exact fun ⟨p⟩ => regular p
  intro d
  have t (x : V) : Fintype.card {a // G.symmetric.tail a = x} = Fintype.card W := by
    rw [Fintype.card_subtype,← d x,← (G.symmetric_degrees x).1,DGraph.outDegree]
    simp
  exact ⟨indexed fun x => Fintype.equivOfCardEq (t x)⟩

variable (P : Ports G W) (H : UGraph W F) [Fintype F] [DecidableEq W]

omit [Fintype F] in
theorem links (p : V × W) :
    (∑ e : E, UGraph.multiplicity p ((graph P H).ends (.inl e))) = 1 := by
  have t := P.pos.sum_comp (fun a => if a = p then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type] at t
  simp only [Fintype.sum_bool] at t
  simpa [UGraph.multiplicity,graph,add_comm] using t

omit [Fintype E] [Fintype W] in
theorem local_sum (p : V × W) :
    (∑ a : V × F, UGraph.multiplicity p ((graph P H).ends (.inr a))) = H.degree p.2 := by
  obtain ⟨x,u⟩ := p
  rw [Fintype.sum_prod_type,sum_eq_single x]
  · apply sum_congr rfl
    intro f _
    change UGraph.multiplicity (x,u) ((H.ends f).map (Prod.mk x)) = UGraph.multiplicity u (H.ends f)
    induction H.ends f using Sym2.inductionOn with
    | _ a b => simp [UGraph.multiplicity]
  · intro y _ ne
    apply sum_eq_zero
    intro f _
    change UGraph.multiplicity (x,u) ((H.ends f).map (Prod.mk y)) = 0
    induction H.ends f using Sym2.inductionOn with
    | _ a b => simp [UGraph.multiplicity,ne]
  simp

theorem degree (p : V × W) : (graph P H).degree p = H.degree p.2 + 1 := by
  rw [UGraph.degree,Fintype.sum_sum_type,links,local_sum,add_comm]

theorem product_regular (d : H.Regular k) : (graph P H).Regular (k+1) :=
  fun p => (degree P H p).trans (congrArg (·+1) (d p.2))

omit [DecidableEq V] [DecidableEq W] [Fintype F] [Fintype E] in
theorem order : (graph P H).order = G.order * H.order := Fintype.card_prod _ _

omit [DecidableEq V] [DecidableEq W] [Fintype W] in
theorem size : (graph P H).size = G.size + G.order * H.size := by
  simp [UGraph.size,UGraph.order]

end Replacement

end
end Xu
