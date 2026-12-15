import XuGraph.Chapter07.GrayLiftLedger

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


structure Listing (F : V → V → Prop) (E : Type) where
  entry : E → V × V
  live : ∀ e, F (entry e).1 (entry e).2
  unique : Function.Injective entry
  asymmetric : ∀ e f, (entry e).swap ≠ entry f
  full : ∀ x y, F x y → ∃ e, entry e = (x,y) ∨ entry e = (y,x)

namespace Listing

variable [Fintype E] (L : Listing F E)

def vector (p : ℕ) : (E → ZMod p) →ₗ[ZMod p] Ledger V p where
  toFun f := ∑ e, f e • step p (L.entry e).1 (L.entry e).2
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,mul_smul]

theorem read (f : E → ZMod p) (e : E) : L.vector p f (L.entry e) = f e := by
  have k (b : E) : ((L.entry b).2,(L.entry b).1) ≠ L.entry e := L.asymmetric b e
  change (∑ b, f b • step p (L.entry b).1 (L.entry b).2) (L.entry e) = _
  simp [sum_apply,step,L.unique.eq_iff,k]

theorem write (p : ℕ) (e : E) : L.vector p (fun f => if f = e then 1 else 0) =
    step p (L.entry e).1 (L.entry e).2 := by
  simp [vector,ite_smul]

theorem covers (p : ℕ) {d : Ledger V p} (h : d ∈ span F p) :
    ∃ f, L.vector p f = d := by
  unfold span at h
  induction h using AddSubgroup.closure_induction with
  | mem d t =>
    obtain ⟨x,y,a,rfl⟩ := t
    obtain ⟨e,r|r⟩ := L.full x y a
    · exact ⟨_,by simpa [r] using L.write p e⟩
    refine ⟨-(fun f => if f = e then 1 else 0),?_⟩
    rw [map_neg,L.write,r]
    exact (reverse _ _ _).symm
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ _ _ a b =>
    obtain ⟨u,rfl⟩ := a
    obtain ⟨v,rfl⟩ := b
    exact ⟨u+v,map_add _ _ _⟩
  | neg _ _ a =>
    obtain ⟨u,rfl⟩ := a
    exact ⟨-u,map_neg _ _⟩

include L in
theorem count (p : ℕ) [NeZero p] : Nat.card (span F p) = p ^ Nat.card E := by
  let f : (E → ZMod p) → span F p := fun d =>
    ⟨L.vector p d,(span F p).sum_mem fun e _ => scale (generator (L.live e) p) _⟩
  have b : Function.Bijective f := by
    constructor
    · intro x y h
      ext e
      have r : L.vector p x = L.vector p y := congrArg Subtype.val h
      rw [← L.read x e,r,L.read]
    rintro ⟨v,a⟩
    obtain ⟨d,rfl⟩ := L.covers _ a
    exact ⟨d,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f b),Nat.card_fun,Nat.card_eq_fintype_card
    (α := ZMod p),ZMod.card]

end Listing

end Lift

end Flags.Cubic

end
end Xu
