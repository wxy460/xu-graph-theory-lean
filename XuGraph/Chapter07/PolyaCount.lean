import XuGraph.Chapter07.PolyaColor
import XuGraph.Chapter06.GraphOrbits

namespace Xu
open Finset Equiv MulAction
open scoped Classical
noncomputable section

namespace Polya

variable {G X Y Z : Type*} [Group G] {R : Type*} [CommSemiring R]

theorem number [Fintype G] [Fintype X] (ρ : G →* Perm X) (Y : Type*) [Fintype Y] :
    ∑ g : G, (Fintype.card Y) ^ Nat.card (Cycles (ρ g)) =
      Nat.card (Classes G (Paint ρ Y)) * Fintype.card G := by
  simpa [factor,orbitSum,mass,← Nat.card_eq_fintype_card] using
    enumeration ρ (fun _ : Y => (1 : ℕ))

open UGraph.DegreeRace
abbrev Labels := UGraph.DegreeRace.Labels
variable {n : ℕ}

def pairAction (n : ℕ) : Labels n →* Perm (Links n) where
  toFun := rename
  map_one' := by
    ext e : 1
    apply Subtype.ext
    change Sym2.map (fun i => i) e.val = e.val
    simp
  map_mul' π τ := by
    ext e : 1
    apply Subtype.ext
    change Sym2.map (π ∘ τ) e.val = Sym2.map π (Sym2.map τ e.val)
    rw [Sym2.map_map]

abbrev Ink (n : ℕ) := Paint (pairAction n) Bool

def drawing (n : ℕ) : Ink n ≃ Draw n false where
  toFun f := ⟨univ.filter (fun x => f.color x = true),by simp [sample]⟩
  invFun S := ⟨fun x => decide (x ∈ S.val)⟩
  left_inv f := by
    apply (readPaint (pairAction n) Bool).injective
    funext x
    change decide (_ ∈ filter _ _) = f.color x
    simp
  right_inv S := by
    apply Subtype.ext
    ext x
    simp

theorem permute (π : Labels n) (f : Ink n) :
    drawing n (π • f) = π • drawing n f := by
  apply Subtype.ext
  ext x
  obtain ⟨e,rfl⟩ := (rename π).surjective x
  change rename π e ∈ univ.filter (fun z => f.color ((rename π).symm z) = true) ↔
    (rename π).toEmbedding e ∈ (univ.filter (fun z => f.color z = true)).map (rename π).toEmbedding
  rw [mem_map']
  simp

theorem iso (f g : Ink n) :
    orbitOf (Labels n) f = orbitOf (Labels n) g ↔
      (graph (drawing n f)).Isomorphic (graph (drawing n g)) := by
  rw [← same_class,criterion,related]
  exact exists_congr fun π => by rw [← permute,Equiv.apply_eq_iff_eq]

abbrev Models (n : ℕ) := Classes (Labels n) (Ink n)

theorem graphs (n : ℕ) :
    ∑ π : Labels n, 2 ^ Nat.card (Cycles (rename π)) =
      Nat.card (Models n) * (n+1).factorial := by
  have h := number (pairAction n) Bool
  rw [Fintype.card_bool,Fintype.card_perm,Fintype.card_fin] at h
  exact h

end Polya

end
end Xu
