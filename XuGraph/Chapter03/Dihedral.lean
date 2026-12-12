import XuGraph.Chapter03.PolygonOrder

namespace Xu.UGraph
variable {V E : Type*} {G : UGraph V E} {n : ℕ}

def Dihedral (f : Fin (n+3) ≃ V) (σ : Equiv.Perm V) :=
  ∃ a : Fin (n+3), (∀ i, σ (f i) = f (a+i)) ∨ (∀ i, σ (f i) = f (a-i))

namespace Prism
abbrev Idx (n : ℕ) := Fin (n+3)

theorem advance (i : Fin (n+2)) : i.castSucc + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add_one,if_neg (Fin.castSucc_lt_last _).ne,Fin.val_succ,Fin.val_castSucc]

theorem rotation_or_reflection (g : Idx n → Idx n) (d : Function.Injective g)
    (h : ∀ i, g i + 1 = g (i+1) ∨ g (i+1)+1 = g i) :
    (∀ i, g i = g 0 + i) ∨ (∀ i, g i = g 0 - i) := by
  have k (i : Idx n) : g (i+1+1) ≠ g i := d.ne (Wheel.two_ne n i)
  rcases h 0 with r|r
  · have all (i : Idx n) : g i + 1 = g (i+1) := by
      induction i using Fin.induction with
      | zero => exact r
      | succ i ih =>
        rw [← advance]
        exact (h (i.castSucc+1)).resolve_right fun m => k i.castSucc (add_right_cancel (m.trans ih.symm))
    left
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => rw [← advance,← all,ih,add_assoc]
  have all (i : Idx n) : g (i+1)+1 = g i := by
    induction i using Fin.induction with
    | zero => exact r
    | succ i ih =>
      rw [← advance]
      exact (h (i.castSucc+1)).resolve_left fun m => k i.castSucc (m.symm.trans ih)
  right
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [← advance,eq_sub_iff_add_eq.mpr (all i.castSucc),ih,sub_sub]

theorem dihedral_iff {C : Finset E} {f : Fin (n+3) ≃ V} (o : (G.onEdges C).PolygonOrder f)
    (σ : Equiv.Perm V) : G.RimSymmetry C σ ↔ Dihedral f σ := by
  constructor
  · intro m
    let g : Idx n → Idx n := fun i => f.symm (σ (f i))
    have u : Function.Injective g := f.symm.injective.comp (σ.injective.comp f.injective)
    have eq (i) : f (g i) = σ (f i) := f.apply_symm_apply _
    have t (i) : g i + 1 = g (i+1) ∨ g (i+1)+1 = g i := by
      rw [← o,eq,eq,← m,o]
      exact .inl rfl
    exact ⟨g 0,(rotation_or_reflection g u t).imp
      (fun e i => (eq i).symm.trans (congrArg f (e i)))
      (fun e i => (eq i).symm.trans (congrArg f (e i)))⟩
  rintro ⟨a,h⟩ x y
  obtain ⟨i,rfl⟩ := f.surjective x
  obtain ⟨j,rfl⟩ := f.surjective y
  rcases h with h|h
  · rw [h,h,o,o,add_assoc,add_assoc,add_right_inj,add_right_inj]
  rw [h,h,o,o]
  constructor
  · rintro (rfl|rfl)
    · right;abel
    left;abel
  rintro (h|h)
  · right
    calc
      j+1 = a - (a-j) + 1 := by abel
      _ = i := by rw [← h];abel
  left
  calc
    i+1 = a - (a-i) + 1 := by abel
    _ = j := by rw [← h];abel

end Prism

theorem permutation_dihedral [Fintype V] [Fintype E] (o : G.order = n+3) (j : G.Block)
    (σ : Equiv.Perm V) : (G.permutationGraph σ).Planar ↔ G.Outerplanar ∧
    ∃ C, G.simpleCore.HamiltonEdges C ∧
      ∃ f : Fin (n+3) ≃ V, (G.simpleCore.onEdges C).PolygonOrder f ∧ Dihedral f σ := by
  rw [permutation_planar (by omega) j]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨C,c,k⟩
    obtain ⟨f,v⟩ := Prism.order_exists c o
    exact ⟨C,c,f,v,(Prism.dihedral_iff v σ).mp k⟩
  rintro ⟨C,c,f,v,k⟩
  exact ⟨C,c,(Prism.dihedral_iff v σ).mpr k⟩

end Xu.UGraph
