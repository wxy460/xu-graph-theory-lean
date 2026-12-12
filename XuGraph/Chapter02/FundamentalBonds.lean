import XuGraph.Chapter02.FundamentalCycles

namespace Xu.UGraph
open Finset
open scoped symmDiff
variable {V E : Type*} (G : UGraph V E) {B C F : Finset E} {e : E}

def CutEdges (B : Finset E) := ∃ S, ∀ e, e ∈ B ↔ e ∈ G.cut S

def IsCut (B : Finset E) := G.CutEdges B ∧ B.Nonempty

def Bond (B : Finset E) := G.IsCut B ∧ ∀ C ⊆ B, G.IsCut C → C = B

theorem cuts_closed [DecidableEq E] : BinaryFamily.Closed G.CutEdges := by
  rintro B C ⟨S,s⟩ ⟨T,t⟩
  refine ⟨S ∆ T,fun e => ?_⟩
  rw [G.cut_symmDiff,Set.mem_symmDiff,mem_symmDiff,s,t]

theorem cut_has_bond (h : G.IsCut B) : ∃ A ⊆ B, G.Bond A := by
  classical
  let X := B.powerset.filter G.IsCut
  have b : B ∈ X := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),h⟩
  obtain ⟨A,m,lt⟩ := exists_min_image X card ⟨_,b⟩
  obtain ⟨a,c⟩ := mem_filter.mp m
  have sub := mem_powerset.mp a
  exact ⟨A,sub,c,fun C d k => eq_of_subset_of_card_le d (lt C
    (mem_filter.mpr ⟨mem_powerset.mpr (d.trans sub),k⟩))⟩

theorem spanning_meets_cut [Finite V] (h : G.SpanningForest F) (b : G.IsCut B) :
    ∃ e ∈ F, e ∈ B := by
  obtain ⟨⟨S,s⟩,a,m⟩ := b
  obtain ⟨e,u,v⟩ := G.same_components.mp h.2 S ⟨a,(s a).mp m⟩
  exact ⟨e,u,(s e).mpr v⟩

theorem unique_cut_on [Finite V] (h : G.SpanningForest F) (b : G.CutEdges B)
    (c : G.CutEdges C) (agree : ∀ a ∈ F, a ∈ B ↔ a ∈ C) : B = C := by
  classical
  ext a
  by_contra ne
  have m : a ∈ B ∆ C := by rw [mem_symmDiff];tauto
  obtain ⟨e,u,v⟩ := G.spanning_meets_cut h ⟨G.cuts_closed b c,a,m⟩
  rw [mem_symmDiff,agree e u] at v
  tauto

variable [Fintype E]

noncomputable def cutFin (S : Set V) : Finset E := by
  classical
  exact univ.filter (· ∈ G.cut S)

theorem mem_cutFin {S : Set V} : e ∈ G.cutFin S ↔ e ∈ G.cut S := by
  simp [cutFin]

noncomputable def bonds : Finset (Finset E) := by
  classical
  exact univ.powerset.filter G.Bond

theorem mem_bonds : B ∈ G.bonds ↔ G.Bond B := by simp [bonds]

variable [Finite V] [DecidableEq E]

theorem coforest_no_bond (h : G.SpanningForest F) (b : G.Bond B) : ¬ B ⊆ Fᶜ := by
  obtain ⟨_,m,n⟩ := G.spanning_meets_cut h b.1
  exact fun sub => mem_compl.mp (sub n) m

theorem bond_insertion (h : G.SpanningForest F) (b : G.Bond B) (sub : B ⊆ insert e Fᶜ) :
    e ∈ B := by
  obtain ⟨a,m,n⟩ := G.spanning_meets_cut h b.1
  have eq := (mem_insert.mp (sub n)).resolve_right fun x => mem_compl.mp x m
  exact eq ▸ n

theorem fundamental_bond (h : G.SpanningForest F) (m : e ∈ F) :
    ∃! B, G.Bond B ∧ B ⊆ insert e Fᶜ := by
  obtain ⟨S,eq⟩ := G.forest_on_iff.mp h.1 _ m
  have cut : G.IsCut (G.cutFin S) := ⟨⟨S,fun _ => G.mem_cutFin⟩,
    e,G.mem_cutFin.mpr ((eq e m).mpr rfl)⟩
  obtain ⟨B,sub,b⟩ := G.cut_has_bond cut
  have incl : B ⊆ insert e Fᶜ := by
    intro a u
    by_cases v : a ∈ F
    · exact mem_insert.mpr (Or.inl ((eq _ v).mp (G.mem_cutFin.mp (sub u))))
    exact mem_insert_of_mem (mem_compl.mpr v)
  refine ⟨B,⟨b,incl⟩,?_⟩
  rintro C ⟨c,i⟩
  apply G.unique_cut_on h c.1.1 b.1.1
  intro a ha
  have out : a ∉ Fᶜ := fun t => mem_compl.mp t ha
  constructor
  · intro u
    rw [(mem_insert.mp (i u)).resolve_right out]
    exact G.bond_insertion h b incl
  intro u
  rw [(mem_insert.mp (incl u)).resolve_right out]
  exact G.bond_insertion h c i

omit [DecidableEq E] [Finite V] in
theorem bond_lower [Fintype V] : G.order - G.components ≤ G.bonds.card := by
  classical
  obtain ⟨F,h⟩ := G.spanning_forest_exists
  choose B prop using fun e : F => (G.fundamental_bond h e.property).exists
  have inj : Function.Injective B := by
    intro a b eq
    have m := G.bond_insertion h (prop a).1 (prop a).2
    rw [eq] at m
    exact Subtype.ext ((mem_insert.mp ((prop b).2 m)).resolve_right
      (fun n => mem_compl.mp n a.property))
  rw [← G.spanning_size h,Nat.add_sub_cancel,← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun e => (⟨B e,G.mem_bonds.mpr (prop e).1⟩ : ↥G.bonds))
    (fun _ _ p => inj (congrArg Subtype.val p)) |>.trans (Fintype.card_coe _).le

end Xu.UGraph
