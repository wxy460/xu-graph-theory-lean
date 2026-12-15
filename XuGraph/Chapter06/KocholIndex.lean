import XuGraph.Chapter06.KocholTask
import XuGraph.Chapter06.KocholRotate

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}

def edges (D : DGraph S E) (B : Finset E) :=
  B.val.map (fun i => s((D.tail i).val,(D.head i).val))

theorem index (a : S.Nonempty) (w : Within L S) :
    ∃ n, ∃ D : DGraph S (Fin n), edges D univ = L := by
  obtain ⟨I,e⟩ := any_darts L
  let f := I.toList.get
  have t (i : Fin I.toList.length) : (f i).1 ∈ S ∧ (f i).2 ∈ S := by
    apply w
    rw [← e,forget]
    apply Multiset.mem_map_of_mem
    exact Multiset.mem_toList.mp (List.get_mem _ i)
  let D : DGraph S (Fin I.toList.length) :=
    {vertices := a.to_subtype
     ends := fun i => (⟨_,(t i).1⟩,⟨_,(t i).2⟩)}
  refine ⟨_,D,?_⟩
  have l : univ.val.map f = I := by
    rw [Fin.univ_val_map,show f = I.toList.get from rfl,List.ofFn_get,Multiset.coe_toList]
  rw [← e,forget]
  exact (Multiset.map_map _ _ _).symm.trans (congrArg (Multiset.map fun v : V × V => s(v.1,v.2)) l)

variable {F₀ : DGraph S E} {p : E → T}

theorem reindex (B : Finset E) (n : ∀ i, p i ≠ 0) :
    ∃ I, forget I = edges F₀ B ∧ ∀ y : S,
      project (net I {y.val}) = ∑ i ∈ B, pulse (F₀.tail i) (F₀.head i) (p i) y := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0,by simp [edges],by simp⟩
  | @insert i B k ih =>
    obtain ⟨I,l,b⟩ := ih
    have u : edges F₀ (insert i B) = s((F₀.tail i).val,(F₀.head i).val) ::ₘ edges F₀ B := by
      rw [edges,insert_val_of_notMem k,Multiset.map_cons]; rfl
    rcases (by decide : ∀ t : T, t ≠ 0 → t = 1 ∨ t = -1) _ (n i) with e|e
    · refine ⟨((F₀.tail i).val,(F₀.head i).val) ::ₘ I,by rw [forget_cons,l,u],fun y => ?_⟩
      rw [raise_one,b,sum_insert k,e]
      simp [pulse]
    refine ⟨((F₀.head i).val,(F₀.tail i).val) ::ₘ I,by rw [forget_cons,l,u,Sym2.eq_swap],fun y => ?_⟩
    rw [lower_one,b,sum_insert k,e]
    simp [pulse]

def lower (A : Finset S) := A.image Subtype.val

@[simp] theorem lower_mem (A : Finset S) (x : S) : x.val ∈ lower A ↔ x ∈ A := by
  simp [lower]

theorem down_sub (A : Finset S) : lower A ⊆ S := by
  intro x i
  obtain ⟨u,_,rfl⟩ := mem_image.mp i
  exact u.property

theorem down_piece {A : Finset S} (a : A.Nonempty) (b : A ≠ univ) : Piece S (lower A) := by
  refine ⟨down_sub _,a.image _,fun w => b ?_⟩
  exact eq_univ_of_forall fun y => (lower_mem A y).mp (w y.property)

theorem down_width [Fintype E] (D : DGraph S E) (A : Finset S) :
    width (edges D univ) (lower A) = D.acrossCount A := by
  rw [width,edges,Multiset.map_map,← sum_eq_multiset_sum,across]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,crosses_mk,lower_mem]

theorem from_labels [Fintype E] (e : edges F₀ univ = P.edges) (w : P.nodes = S)
    (k : ∀ v : S, bd F₀ p v + project (P.off {v.val}) = 0)
    (z : ∀ i, p i ≠ 0) : Solved P := by
  obtain ⟨I,f,h⟩ := reindex (F₀ := F₀) univ z
  refine ⟨I,f.trans e,fun v m => ?_⟩
  let x : S := ⟨v,w ▸ m⟩
  rw [map_add,show project (net I {v}) = _ from h x]
  exact k x

end Kochol

end
end Xu
