import XuGraph.Chapter01.LineGraph
import XuGraph.Chapter01.Petersen

namespace Xu.Petersen

def pairs : UGraph (Fin 5) (Bool × Fin 5) :=
  ⟨inferInstance,fun ⟨b,i⟩ => if b then s(i+3,i+4) else s(i,i+2)⟩

theorem pairs_complete : pairs.Complete := by
  unfold UGraph.Complete UGraph.Simple UGraph.Loop Function.Injective UGraph.Adj
  decide +kernel

theorem simple : petersen.Simple := by
  unfold UGraph.Simple UGraph.Loop Function.Injective
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem complement_line : (petersen.toSimpleGraph simple)ᶜ = pairs.line := by
  ext x y
  revert x y
  simp only [SimpleGraph.compl_adj,UGraph.toSimpleGraph_adj]
  decide +kernel

theorem complement_iso :
    Nonempty ((petersen.toSimpleGraph simple)ᶜ ≃g (⊤ : SimpleGraph (Fin 5)).lineGraph) := by
  rw [complement_line]
  let K := (⊤ : SimpleGraph (Fin 5))
  let f : Bool × Fin 5 → K.edgeSet :=
    fun p => ⟨pairs.ends p,by
      have h := pairs_complete.1.1 p
      unfold UGraph.Loop at h
      simpa [K,SimpleGraph.edgeSet_top] using h⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun x y h => pairs_complete.1.2 (congrArg Subtype.val h)
    · rintro ⟨e,he⟩
      obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
      have xy := (K.mem_edgeSet.mp he).ne
      obtain ⟨p,hp⟩ := pairs_complete.2 x y xy
      exact ⟨p,Subtype.ext hp⟩
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩⟩
  intro x y
  change K.lineGraph.Adj (f x) (f y) ↔ _
  rw [SimpleGraph.lineGraph_adj_iff_exists,ne_eq,bij.1.eq_iff]
  rfl

end Xu.Petersen
