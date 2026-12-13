import XuGraph.Chapter07.OrbitPartition
import XuGraph.Chapter01.TournamentDeletion
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace OrbitPartition
variable {R : V → V → Prop} {P : Finset V → Prop} {A B : Finset V}

def stabilizer (R : V → V → Prop) (A : Finset V) : Subgroup (relGroup R) where
  carrier := {p | ∀ x, p.val x ∈ A ↔ x ∈ A}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {p q} i j x => (i (q.val x)).trans (j x)
  inv_mem' := fun {p} i x => by simpa using (i (p.val.symm x)).symm

theorem stabilizer_iff (p : relGroup R) : p ∈ stabilizer R A ↔ A.map p.val.toEmbedding = A := by
  constructor
  · intro t
    ext z
    obtain ⟨u,rfl⟩ := p.val.surjective z
    exact (mem_map' p.val.toEmbedding).trans (t u).symm
  intro h z
  nth_rw 1 [← h]
  exact mem_map' p.val.toEmbedding

def restriction (R : V → V → Prop) (A : Finset V) :
    stabilizer R A →* relGroup (inducedRel R A) where
  toFun p := ⟨p.val.val.subtypePerm p.property,fun x y => p.val.property x y⟩
  map_one' := by apply Subtype.ext;ext;rfl
  map_mul' _ _ := by apply Subtype.ext;ext;rfl

theorem restriction_kernel (p : stabilizer R A) :
    p ∈ (restriction R A).ker ↔ ∀ x ∈ A, p.val.val x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro e x i
    exact congrArg (fun v : relGroup (inducedRel R A) => (v.val ⟨x,i⟩).val) e
  intro t
  apply Subtype.ext
  apply Equiv.ext
  exact fun x => Subtype.ext (t x.val x.property)

def embedQuotient (R : V → V → Prop) (A : Finset V) :
    (stabilizer R A ⧸ (restriction R A).ker) →* relGroup (inducedRel R A) :=
  (restriction R A).range.subtype.comp
    (QuotientGroup.quotientKerEquivRange (restriction R A)).toMonoidHom

theorem embed_injective (R : V → V → Prop) (A : Finset V) :
    Function.Injective (embedQuotient R A) :=
  Subtype.val_injective.comp (QuotientGroup.quotientKerEquivRange (restriction R A)).injective

theorem acts (b : OrbitPartition R P m) (a : P A) (x y : (A : Set V)) :
    ∃ p : stabilizer R A, (restriction R A p).val x = y := by
  obtain ⟨p,t,h⟩ := b.into a a x.property y.property
  exact ⟨⟨p,(stabilizer_iff p).mpr h⟩,Subtype.ext t⟩

theorem induced_iso {D : DGraph V E} (b : OrbitPartition D.Arc P m) (s : D.Simple)
    (a : P A) (c : P B) (i : (A : Set V).Nonempty) (j : (B : Set V).Nonempty) :
    (D.induce i).Isomorphic (D.induce j) := by
  obtain ⟨p,h⟩ := b.similar a c
  have g (S : Set V) (n : S.Nonempty) : Function.Injective (D.induce n).ends :=
    fun _ _ e => Subtype.ext (s.2 (congrArg (Prod.map Subtype.val Subtype.val) e))
  rw [DGraph.iso_iff (g _ i) (g _ j)]
  have m (u : V) : u ∈ (A : Set V) ↔ p.val u ∈ (B : Set V) := by
    rw [← h]
    exact (mem_map' p.val.toEmbedding).symm
  let f : (A : Set V) ≃ (B : Set V) := p.val.subtypeEquiv m
  refine ⟨f,fun x y => ?_⟩
  rw [D.induce_arc,D.induce_arc]
  exact p.property x y

theorem induced_transitive {D : DGraph V E} (b : OrbitPartition D.Arc P m) (a : P A)
    (i : (A : Set V).Nonempty) : (D.induce i).VertexTransitive := by
  have e : (D.induce i).Arc = inducedRel D.Arc A :=
    funext fun x => funext fun y => propext (D.induce_arc i x y)
  rw [DGraph.VertexTransitive,e]
  exact b.induced a

end OrbitPartition

end
end Xu
