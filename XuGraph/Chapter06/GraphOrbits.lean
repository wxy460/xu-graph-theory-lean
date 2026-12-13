import XuGraph.Chapter06.RenameVertices
import XuGraph.Chapter06.OrbitEstimates

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

abbrev Draw (n : ℕ) (o : Bool) := ↥(sample n o)

variable {o : Bool}

def applyPerm (π : Labels n) (S : Draw n o) : Draw n o :=
  ⟨S.val.map (rename π).toEmbedding,by
    cases o
    · simp [sample]
    have i : S.val ∈ univ.erase (∅ : Finset (Links n)) := S.property
    simpa [sample] using (mem_erase.mp i).1⟩

scoped instance action (n : ℕ) (o : Bool) : MulAction (Labels n) (Draw n o) where
  smul := applyPerm
  one_smul S := by
    refine Subtype.ext ?_
    change S.val.map _ = S.val
    have e : (rename (1 : Labels n)).toEmbedding = Function.Embedding.refl _ := by
      ext f : 1
      apply Subtype.ext
      change Sym2.map (fun i => i) f.val = f.val
      simp
    rw [e,map_refl]
  mul_smul π τ S := by
    refine Subtype.ext ?_
    change S.val.map _ = (S.val.map (rename τ).toEmbedding).map (rename π).toEmbedding
    rw [map_map]
    congr 1
    ext e : 1
    apply Subtype.ext
    change Sym2.map (π ∘ τ) e.val = Sym2.map π (Sym2.map τ e.val)
    rw [Sym2.map_map]

def graph (S : Draw n o) := (all n).onEdges S.val

theorem lift_iff (S T : Draw n o) (π : Labels n) :
    π • S = T ↔ ∃ f : (graph S).Iso (graph T), f.vertex = π := by
  constructor
  · intro t
    have e (z : Links n) : z ∈ S.val ↔ rename π z ∈ T.val := by
      subst T
      exact (mem_map' (rename π).toEmbedding).symm
    exact ⟨⟨π,(rename π).subtypeEquiv e,fun _ => rfl⟩,rfl⟩
  rintro ⟨f,rfl⟩
  have m (e : S.val) : rename f.vertex e.val = (f.edge e).val :=
    Subtype.ext (f.map_ends e).symm
  apply Subtype.ext
  change S.val.map (rename f.vertex).toEmbedding = T.val
  ext z
  constructor
  · intro i
    obtain ⟨e,u,rfl⟩ := mem_map.mp i
    change rename f.vertex e ∈ T.val
    rw [show rename f.vertex e = _ from m ⟨e,u⟩]
    exact (f.edge ⟨e,u⟩).property
  intro i
  obtain ⟨e,a⟩ := f.edge.surjective ⟨z,i⟩
  exact mem_map.mpr ⟨e.val,e.property,(m e).trans (congrArg Subtype.val a)⟩

theorem same_class (S T : Draw n o) :
    key (Labels n) S = key (Labels n) T ↔ (graph S).Isomorphic (graph T) := by
  rw [eq_comm,related]
  constructor
  · rintro ⟨π,h⟩
    exact ⟨((lift_iff S T π).mp h).choose⟩
  rintro ⟨f⟩
  exact ⟨f.vertex,(lift_iff _ _ _).mpr ⟨f,rfl⟩⟩

theorem fixed_le (o : Bool) (π : Labels n) :
    Nat.card (MulAction.fixedBy (Draw n o) π) ≤ (fixed (rename π)).card := by
  let f (S : MulAction.fixedBy (Draw n o) π) : ↥(fixed (rename π)) :=
    ⟨S.val.val,fixed_iff.mpr (congrArg Subtype.val (MulAction.mem_fixedBy.mp S.property))⟩
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f
    (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

end DegreeRace

end Xu.UGraph
