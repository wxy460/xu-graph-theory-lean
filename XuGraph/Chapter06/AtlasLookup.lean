import XuGraph.Chapter06.EdgeAtlas

namespace Xu.UGraph
open Set
open scoped Classical
namespace Atlas
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {n a b m : ℕ}

def lookup (n a : ℕ) := cards.find? fun C => C.key == (n,score n a)

theorem result [Fintype V] (l : Labels G n a) (s : G.Simple) (c : G.Connected) (u : n ≤ 6) :
    ∃ C ∈ cards, lookup n a = some C ∧ C.Fits G := by
  obtain ⟨C,⟨b,t⟩,_⟩ := unique_label s c ((number l).le.trans u)
  have e := (number t.2).symm.trans (number l)
  have p : Labels G n C.a := e ▸ t.2
  have r : C.key = (n,score n a) := by
    unfold Card.key
    rw [e,same_score p l ((iso_iff s.2 s.2).mpr ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩)]
  refine ⟨C,b,?_,t⟩
  unfold lookup
  cases q : cards.find? _ with
  | none => exact (List.find?_eq_none.mp q _ b (beq_iff_eq.mpr r)).elim
  | some D =>
    have y := List.mem_of_find?_eq_some q
    have z := List.find?_some q
    simp only [beq_iff_eq] at z
    exact congrArg some ((List.nodup_map_iff_inj_on distinct).mp signatures D y C b
      (z.trans r.symm))

theorem lookup_correct [Fintype V] [Fintype E] [DecidableEq V] (l : Labels G n a)
    (s : G.Simple) (c : G.Connected) (u : n ≤ 6) :
    (lookup n a).map Card.k = some G.chiEdge ∧
    ((lookup n a).map Card.second = some true ↔ G.ClassTwo) := by
  obtain ⟨C,b,q,t⟩ := result l s c u
  rw [q,(Card.classify (checked b) t).1,(card_numbers b t).2.2]
  simp

end Atlas

end Xu.UGraph
