import XuGraph.Chapter07.GrayQuadTables
import XuGraph.Chapter07.GrayNineForms

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {C : Quad}

def FiveForms (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W) :=
  Fits R p q grid0 ∨ Fits R p q grid1 ∨ Fits R p q grid2 ∨
  Fits R p q grid3 ∨ Fits R p q grid4 ∨ Fits R p q grid5

def orderA : Equiv.Perm (Fin 4) :=
  ⟨![3,1,2,0],![3,1,2,0],by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩

def orderB : Equiv.Perm (Fin 4) :=
  ⟨![3,2,0,1],![2,3,1,0],by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩

theorem reorder_six : reorder grid6 orderA orderB = grid4 := by
  funext i j
  exact (by decide +kernel : ∀ i j, reorder grid6 orderA orderB i j = grid4 i j) i j

theorem reorder_seven : reorder grid7 orderB orderA = grid4 := by
  funext i j
  exact (by decide +kernel : ∀ i j, reorder grid7 orderB orderA i j = grid4 i j) i j

variable [Finite V] [Finite W] [Finite K] {l : Fin 4 → V} {r : Fin 4 → W}

omit [Finite V] in
theorem Matches.complete (a : Matches R p q l r C) (h : Board R) (w : FreeOn q) :
    ∀ i, ∑ j, C i j = 3 := by
  intro i
  haveI : IsEmpty (Tip R q (l i)) := ⟨fun x => x.property.2 (w _)⟩
  simpa using a.slots h i

theorem Paired.five_forms (d : Paired R p q) (h : Board R) (k : Nat.card K = 5)
    (b : Nat.card V = 20) : FiveForms R p q := by
  have o : Odd (Nat.card K) := by rw [k];decide
  have c : Nat.Coprime (Nat.card K) 3 := by rw [k];decide
  have i := d.free h o c
  have j := d.turn.free h.turn o c
  obtain ⟨l,u⟩ := i.chart (n := 4) (by omega)
  obtain ⟨r,v⟩ := j.chart (n := 4) (by rw [← h.equal];omega)
  have s := Trunks.matches (R := R) (i.trunks u) (j.trunks v)
  obtain ⟨C,⟨x,y,z⟩,m⟩ := s.maximize mark
  have e := z.shape d h o (by omega)
  have g : Full C := ⟨z.complete h j,(z.turn d).complete h.turn i⟩
  rcases eight_grids m e g with c|c|c|c|c|c|c|c
  · exact .inl (c ▸ z.fits)
  · exact .inr (.inl (c ▸ z.fits))
  · exact .inr (.inr (.inl (c ▸ z.fits)))
  · exact .inr (.inr (.inr (.inl (c ▸ z.fits))))
  · exact .inr (.inr (.inr (.inr (.inl (c ▸ z.fits)))))
  · exact .inr (.inr (.inr (.inr (.inr (c ▸ z.fits)))))
  · subst C
    rw [FiveForms,← reorder_six]
    exact .inr (.inr (.inr (.inr (.inl (z.permute orderA orderB).fits))))
  subst C
  rw [FiveForms,← reorder_seven]
  exact .inr (.inr (.inr (.inr (.inl (z.permute orderB orderA).fits))))

end Flags.Cubic

end
end Xu
