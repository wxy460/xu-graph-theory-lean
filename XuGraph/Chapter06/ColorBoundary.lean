import XuGraph.Chapter06.BoundaryColor
import XuGraph.Chapter03.FaryRotate

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

variable {S T U : Set V}

def Aligned (S : Set V) (a b : V → Fin 4) :=
  ∀ u ∈ S, ∀ v ∈ S, a u = a v ↔ b u = b v

theorem Aligned.perm [Nonempty V] {a b : V → Fin 4} (w : Aligned S a b) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ x ∈ S, σ (a x) = b x := by
  let f := b ∘ Function.invFunOn a S
  have m (x) (h : x ∈ S) : f (a x) = b x := by
    obtain ⟨i,k⟩ := Function.invFunOn_pos (f := a) (s := S) (b := a x) ⟨x,h,rfl⟩
    exact (w _ i _ h).mp k
  have t : InjOn f (a '' S) := by
    rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ k
    rw [m _ i,m _ j] at k
    exact (w _ i _ j).mpr k
  have d : MapsTo f (a '' S) (Finset.univ : Finset (Fin 4)) := fun _ _ => Finset.mem_univ _
  obtain ⟨q,r⟩ := d.exists_equiv_extend_of_card_eq (Finset.card_univ.symm) t
  exact ⟨q.trans (⟨Subtype.val,fun z => ⟨z,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩ :
    (Finset.univ : Finset (Fin 4)) ≃ Fin 4),fun x i => (r _ (mem_image_of_mem a i)).trans (m x i)⟩

structure ColorBoundary (G : UGraph V E) (S T U : Set V) where
  left : G.Cap S T
  right : G.Cap S U
  overlap : ∀ v ∈ T, v ∈ U → v ∈ S
  edges : ∀ a b, G.Adj a b → (a ∈ T ∧ b ∈ T) ∨ (a ∈ U ∧ b ∈ U)

namespace ColorBoundary

theorem paste (q : G.ColorBoundary S T U) {a b : V → Fin 4}
    (f : G.ProperOn T a) (g : G.ProperOn U b) (w : Aligned S a b) : G.Colorable 4 := by
  letI := G.vertices
  obtain ⟨σ,k⟩ := w.perm
  let c (z) := if z ∈ T then σ (a z) else b z
  have l (v) (i : v ∈ U) : c v = b v := by
    unfold c
    split
    next p => exact k _ (q.overlap _ p i)
    rfl
  refine ⟨c,fun v z e => ?_⟩
  rcases q.edges v z e with ⟨i,j⟩|⟨i,j⟩
  · simp only [c,if_pos i,if_pos j]
    exact σ.injective.ne (f _ i _ j e)
  rw [l v i,l z j]
  exact g _ i _ j e

theorem missing [Fintype V] [Fintype E] (q : G.ColorBoundary S T U) (m : G.MinimumFour) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬G.Adj x y := by
  by_contra! a
  obtain ⟨f,p⟩ := m.paint q.left.small
  obtain ⟨g,r⟩ := m.paint q.right.small
  apply m.2.2.1 (q.paste p r ?_)
  intro x i y j
  by_cases e : x = y
  · simp [e]
  exact iff_of_false (p _ (q.left.sub i) _ (q.left.sub j) (a _ i _ j e))
    (r _ (q.right.sub i) _ (q.right.sub j) (a _ i _ j e))

theorem opposite [Fintype V] [Fintype E] (q : G.ColorBoundary S T U) (m : G.MinimumFour)
    (i : x ∈ S) (j : y ∈ S) (d : x ≠ y) (e : ¬G.Adj x y) :
    ∃ z ∈ S, ∃ w ∈ S, z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ z ≠ w ∧ ¬G.Adj z w := by
  obtain ⟨f,p,a⟩ := m.pair q.left i j d e
  obtain ⟨g,r,b⟩ := m.pair q.right i j d e
  by_contra! h
  have v (T) (k : S ⊆ T) (c) (s : G.ProperOn T c) (u : MinimumFour.SamePair S x y c)
      (z) (t : z ∈ S) (w) (l : w ∈ S) :
      c z = c w ↔ z = w ∨ z = x ∧ w = y ∨ z = y ∧ w = x := by
    have p := u.2 z t
    have r := u.2 w l
    have b := u.1
    have a : z ≠ x → z ≠ y → w ≠ x → w ≠ y → z ≠ w → c z ≠ c w :=
      fun v i j l' n => s _ (k t) _ (k l) (h _ t _ l v i j l' n)
    clear * - a b d p r
    constructor
    · intro f
      by_cases i : z = x
      · rcases eq_or_ne w x with e|e
        · exact .inl (i.trans e.symm)
        exact .inr (.inl ⟨i,by_contra fun g => r e g (i ▸ f)⟩)
      by_cases j : z = y
      · rcases eq_or_ne w y with e|e
        · exact .inl (j.trans e.symm)
        exact .inr (.inr ⟨j,by_contra fun g => r g e (b.trans (j ▸ f))⟩)
      have u : w ≠ x := fun e => p i j ((congrArg c e.symm).trans f.symm)
      have v : w ≠ y := fun e => p i j (b.trans ((congrArg c e.symm).trans f.symm))
      exact .inl (by_contra fun n => a i j u v n f)
    rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact b
    exact b.symm
  exact m.2.2.1 (q.paste p r fun z t w l =>
    (v _ q.left.sub f p a z t w l).trans (v _ q.right.sub g r b z t w l).symm)

end ColorBoundary

end

end Xu.UGraph
