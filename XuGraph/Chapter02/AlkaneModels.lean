import XuGraph.Chapter02.Alkanes

namespace Xu.UGraph

theorem iso_degree {V E W I : Type*} {G : UGraph V E} {H : UGraph W I}
    [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] (p : G.Iso H) (x : V) :
    H.degree (p.vertex x) = G.degree x := by
  unfold degree
  rw [← Equiv.sum_comp p.edge]
  apply Finset.sum_congr rfl
  intro e _
  rw [p.map_ends]
  induction G.ends e using Sym2.inductionOn with
  | _ a b => simp [multiplicity]

end Xu.UGraph

namespace Xu.Alkane
variable {k : ℕ}

def model (p : Fin k → Fin (k+1)) : UGraph (Fin (k+1)) (Fin k) :=
  ⟨inferInstance,fun i => s(p i,i.succ)⟩

theorem model_tree (p : Fin k → Fin (k+1)) (lt : ∀ i, p i < i.succ) : (model p).Tree := by
  have reach (v) : (model p).related.r 0 v := by
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      cases v using Fin.cases with
      | zero => exact Relation.ReflTransGen.refl
      | succ i => exact Relation.ReflTransGen.tail (ih _ (lt i)) ⟨i,rfl⟩
  exact (model p).tree_size.mpr ⟨fun x y => (model p).related.trans
    ((model p).related.symm (reach x)) (reach y),by simp [UGraph.order,UGraph.size]⟩

def methane : Fin 4 → Fin 5 := ![0,0,0,0]
def ethane : Fin 7 → Fin 8 := ![0,0,0,0,1,1,1]
def propane : Fin 10 → Fin 11 := ![0,1,0,0,0,1,1,2,2,2]
def butane : Fin 13 → Fin 14 := ![0,1,2,0,0,0,1,1,2,2,3,3,3]
def isobutane : Fin 13 → Fin 14 := ![0,0,0,0,1,1,1,2,2,2,3,3,3]

set_option maxHeartbeats 800000 in
theorem examples :
    (model methane).Alkane 1 4 ∧ (model ethane).Alkane 2 6 ∧ (model propane).Alkane 3 8 ∧
    (model butane).Alkane 4 10 ∧ (model isobutane).Alkane 4 10 := by
  refine ⟨⟨model_tree _ ?_,?_⟩,⟨model_tree _ ?_,?_⟩,⟨model_tree _ ?_,?_⟩,
    ⟨model_tree _ ?_,?_⟩,⟨model_tree _ ?_,?_⟩⟩ <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem isomers : ¬ (model isobutane).Isomorphic (model butane) := by
  rintro ⟨p⟩
  have a : ∀ v, (model isobutane).degree v = 4 → v ≠ 0 →
      ∃ e, (model isobutane).ends e = s(0,v) := by decide +kernel
  have b : ∀ x, (model butane).degree x = 4 → ∃ v, (model butane).degree v = 4 ∧ v ≠ x ∧
      ¬ ∃ e, (model butane).ends e = s(x,v) := by decide +kernel
  obtain ⟨v,h,n,r⟩ := b (p.vertex 0) (by rw [UGraph.iso_degree];decide +kernel)
  obtain ⟨w,rfl⟩ := p.vertex.surjective v
  rw [UGraph.iso_degree] at h
  obtain ⟨e,j⟩ := a w h (fun e => n (congrArg _ e))
  exact r ⟨p.edge e,by rw [p.map_ends,j];rfl⟩

end Xu.Alkane
