import XuGraph.Chapter01.OrePosa

namespace Xu
open Finset SimpleGraph
open scoped Classical

theorem Chain.circular_order {n : ℕ} {E : Type*} {R : E → Fin (n+1) → Fin (n+1) → Prop}
    {ends : E → Sym2 (Fin (n+1))} (ok : Compatible R ends) (hn : 2 ≤ n)
    (next : ∀ x, ∃ e, R e x (x+1)) : Hamiltonian R := by
  have segment (v : Fin (n+1)) : ∃ p : Chain R 0 v, p.Simple ∧
      ∀ i, i ∈ p.vertices ↔ i ≤ v := by
    induction v using Fin.induction with
    | zero => exact ⟨.nil _,List.nodup_singleton _,fun i => by simp [vertices]⟩
    | succ k ih =>
      obtain ⟨p,nd,cover⟩ := ih
      obtain ⟨e,r⟩ := next k.castSucc
      have eq : k.castSucc + 1 = k.succ := by
        apply Fin.ext
        rw [Fin.val_add_one,if_neg (Fin.castSucc_lt_last k).ne,Fin.val_succ,Fin.val_castSucc]
      rw [eq] at r
      refine ⟨p.snoc e r,?_,?_⟩
      · rw [Simple,snoc_vertices,List.nodup_append]
        refine ⟨nd,List.nodup_singleton _,fun a ha b hb h => ?_⟩
        exact (Fin.castSucc_lt_succ (i := k)).not_ge
          ((h.trans (List.mem_singleton.mp hb)) ▸ ((cover a).mp ha))
      intro i
      rw [snoc_vertices,List.mem_append,List.mem_singleton,cover]
      have s := Fin.val_succ k
      have c := Fin.val_castSucc k
      omega
  obtain ⟨p,nd,cover⟩ := segment (Fin.last n)
  have all (v) := (cover v).mpr (Fin.le_last _)
  have len := p.span_length nd all
  rw [Fintype.card_fin] at len
  obtain ⟨e,h⟩ := next (Fin.last n)
  rw [Fin.last_add_one] at h
  exact ⟨_,.cons e h p,cycle_cons ok h p nd (by omega),fun v => List.mem_cons_of_mem _ (all v)⟩

namespace Hamilton

theorem polygon_hamiltonian (n : ℕ) : HasCycle (cycleGraph (n+3)) := by
  let G := UGraph.asGraph (cycleGraph (n+3))
  apply Chain.circular_order (R := G.step) (ends := G.ends) (fun _ _ _ h => h) (by omega)
  intro x
  apply (UGraph.asGraph_adj _ _ _).mpr
  exact cycleGraph_adj.mpr (.inr (by abel))

theorem polygon_exception (n : ℕ) :
    HasCycle (cycleGraph (n+6)) ∧ ¬DiracCondition (cycleGraph (n+6)) ∧
      ¬OreCondition (cycleGraph (n+6)) ∧ ¬PosaCondition (cycleGraph (n+6)) := by
  have deg (v : Fin (n+6)) : @SimpleGraph.degree _ (cycleGraph (n+6)) v
      (@neighborSetFintype _ (cycleGraph (n+6)) _ (fun _ _ => Classical.propDecidable _) v) = 2 := by
    rw [Subsingleton.elim (@neighborSetFintype _ (cycleGraph (n+6)) _
      (fun _ _ => Classical.propDecidable _) v)
      (inferInstance : Fintype ((cycleGraph (n+6)).neighborSet v))]
    exact cycleGraph_degree_three_le (n := n+3)
  have fail : ¬StrictRange (cycleGraph (n+6)) := by
    intro p
    have k := p 2 (by decide) (by rw [Fintype.card_fin];omega)
    have eq : low (cycleGraph (n+6)) 2 = univ := eq_univ_of_forall fun v =>
      mem_filter.mpr ⟨mem_univ _,(deg v).le⟩
    rw [eq,card_univ,Fintype.card_fin] at k
    omega
  have no := mt ore_implies_strict fail
  exact ⟨polygon_hamiltonian (n+3),mt dirac_implies_ore no,no,mt pos_strict fail⟩

end Hamilton
end Xu
