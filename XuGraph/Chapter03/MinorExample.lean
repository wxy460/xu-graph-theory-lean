import XuGraph.Chapter03.SubcubicCriteria

namespace Xu.UGraph

namespace Fig319

def original : Fin 8 → Fin 7 × Fin 7 :=
  ![(1,2),(1,0),(1,5),(2,6),(2,3),(0,5),(6,3),(3,4)]

def retained (e : Fin 5) := original (Fin.castLE (by decide) e)

def star : Fin 4 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(0,4)]

def pick : Fin 5 ↪ {v : Fin 7 // v ≠ 2} :=
  ⟨![⟨1,by decide⟩,⟨0,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩,⟨3,by decide⟩],by
    unfold Function.Injective
    decide +kernel⟩

def keep : Fin 4 ↪ {e : Fin 5 // e ≠ 0} :=
  ⟨fun e => ⟨e.succ,Fin.succ_ne_zero _⟩,fun _ _ h => Fin.succ_injective _ (congrArg Subtype.val h)⟩

theorem remove : (Grid.graph retained).MinorOf (Grid.graph original) :=
  .sub (φ := Function.Embedding.refl _) (j := Fin.castLEEmb (by decide)) (fun _ => rfl)

theorem isolated : ∀ e, ¬(Grid.graph retained).Inc e 4 := by
  unfold Inc
  decide +kernel

theorem merge : (Grid.graph star).MinorOf (Grid.graph retained) := by
  have n : (1 : Fin 7) ≠ 2 := by decide
  have p : (Grid.graph retained).ends 0 = s(1,2) := rfl
  refine .contract n p (.sub (φ := pick) (j := keep) ?_)
  intro i
  change Sym2.map pick s((star i).1,(star i).2) =
    Sym2.map (identifyEnds n) s((retained (keep i).val).1,(retained (keep i).val).2)
  rw [Sym2.map_mk,Sym2.map_mk]
  have q : ∀ v : Fin 7, (identifyEnds n v).val = if v = 2 then 1 else v := by
    intro v
    by_cases c : v = 2
    · subst v;rw [identify_self,if_pos rfl]
    rw [identify_other n c,if_neg c]
  have r : ∀ j, (pick (star j).1).val =
      (if (retained (keep j).val).1 = 2 then 1 else (retained (keep j).val).1) ∧
      (pick (star j).2).val =
      (if (retained (keep j).val).2 = 2 then 1 else (retained (keep j).val).2) := by
    decide +kernel
  exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext ((r i).1.trans (q _).symm),
    Subtype.ext ((r i).2.trans (q _).symm)⟩)

theorem minor : (Grid.graph star).MinorOf (Grid.graph original) := merge.trans remove

end Fig319

theorem fig320_left : (Kfour.deletedEdge 0).Outerplanar := by
  have s := Kfour.deleted_simple Grid.k4_complete.1 0
  apply outer_of_apex
  apply StraightPlanar.planar
  apply straight_missing (apex_simple s) (by decide) (a := some 0) (b := some 1) (by decide)
  rw [apex_adj]
  rintro ⟨d,h⟩
  exact d.property (Grid.k4_complete.1.2 h)

end Xu.UGraph
