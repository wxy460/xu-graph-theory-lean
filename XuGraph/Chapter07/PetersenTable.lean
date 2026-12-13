import XuGraph.Chapter07.PetersenGroup

namespace Xu.Petersen

abbrev Site := Bool × Fin 5

def sites : List Site := [false,true].flatMap fun b => (List.finRange 5).map fun i => (b,i)

def pairEnds (v : Site) : Fin 5 × Fin 5 :=
  if v.1 then (v.2+3,v.2+4) else (v.2,v.2+2)

theorem pairEnds_spec (v : Site) : pairs.ends v = s((pairEnds v).1,(pairEnds v).2) := by
  rcases v with ⟨_|_,i⟩ <;> rfl

def labelOf (s : Sym2 (Fin 5)) : Site :=
  (sites.find? fun v => decide (pairs.ends v = s)).getD (false,0)

theorem labelOf_ends (v : Site) : labelOf (pairs.ends v) = v := by
  revert v
  decide +kernel

def move (p : Fin 5 → Fin 5) (v : Site) : Site := labelOf ((pairs.ends v).map p)

theorem move_spec (p : Equiv.Perm (Fin 5)) (v : Site) :
    move p v = (pointIso.symm p).val v := by
  let g := (UGraph.completeGroupIso pairs_complete).symm p
  have t : pairs.ends ((pointIso.symm p).val v) = (pairs.ends v).map p :=
    UGraph.edgeAction_ends pairs_complete.1 g v
  rw [move,← t,labelOf_ends]

theorem every_action (f : Site → Site) :
    (∃ p : petersen.pointGroup, f = p.val) ↔ ∃! q : Equiv.Perm (Fin 5), f = move q := by
  have t (q : Equiv.Perm (Fin 5)) : move q = (pointIso.symm q).val := funext (move_spec q)
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨pointIso p,by dsimp only;rw [t,pointIso.symm_apply_apply],?_⟩
    intro q h
    rw [t] at h
    exact pointIso.symm.injective (by rw [pointIso.symm_apply_apply];exact Subtype.ext (Equiv.ext (congrFun h.symm)))
  rintro ⟨q,rfl,_⟩
  exact ⟨pointIso.symm q,t q⟩

end Xu.Petersen
