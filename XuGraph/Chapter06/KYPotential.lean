import XuGraph.Chapter06.Chromatic
import Mathlib.Data.Finset.Prod

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

def Proper (G : SimpleGraph V) (S : Finset V) (f : V → Fin 3) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → G.Adj x y → f x ≠ f y

def Paint (G : SimpleGraph V) (S : Finset V) := ∃ f, Proper G S f

def pairs (G : SimpleGraph V) (S : Finset V) :=
  (S ×ˢ S).filter fun p => G.Adj p.1 p.2

theorem mem_pairs : (x,y) ∈ pairs G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  simp [pairs,and_assoc]

theorem pairs_mono (h : R ⊆ S) : pairs G R ⊆ pairs G S := by
  rintro ⟨x,y⟩ e
  obtain ⟨a,b,t⟩ := mem_pairs.mp e
  exact mem_pairs.mpr ⟨h a,h b,t⟩

def pot (G : SimpleGraph V) (S : Finset V) : ℤ :=
  10 * (S.card : ℤ) - 3 * (pairs G S).card

def Sparse (G : SimpleGraph V) (S : Finset V) :=
  ∀ T ⊆ S, T.Nonempty → 4 < pot G T

structure Failure (G : SimpleGraph V) (S : Finset V) : Prop where
  whole : 4 < pot G S
  no : ¬ Paint G S
  proper : ∀ {R : Finset V}, R ⊂ S → Paint G R
  obstacle : ∀ {H : SimpleGraph V} {R : Finset V}, #R < #S → ¬ Paint H R →
    ∃ T ⊆ R, ¬ Paint H T ∧ pot H T ≤ 4

theorem Sparse.sub (h : Sparse G S) (i : R ⊆ S) : Sparse G R :=
  fun _ m => h _ (m.trans i)

theorem occupied (n : ¬ Paint G S) : S.Nonempty := by
  by_contra! z
  subst S
  exact n ⟨fun _ => 0, fun _ i => (notMem_empty _ i).elim⟩

theorem Failure.less (b : Failure G S) (H : SimpleGraph V) (R : Finset V) (i : #R < #S)
    (s : Sparse H R) : Paint H R := by
  by_contra n
  obtain ⟨T,t,k,r⟩ := b.obstacle i n
  exact (s T t (occupied k)).not_ge r

theorem small_pairs (G : SimpleGraph V) (S : Finset V) :
    #(pairs G S) ≤ #S * #S - #S := by
  rw [← offDiag_card]
  apply card_le_card
  rintro ⟨x,y⟩ e
  obtain ⟨a,b,t⟩ := mem_pairs.mp e
  exact mem_offDiag.mpr ⟨a,b,t.ne⟩

theorem small_pot (G : SimpleGraph V) (i : S.Nonempty) (l : #S ≤ 3) :
    10 ≤ pot G S ∧ (2 ≤ #S → 12 ≤ pot G S) := by
  have j := card_pos.mpr i
  have m := small_pairs G S
  unfold pot
  have d : #S = 1 ∨ #S = 2 ∨ #S = 3 := by omega
  rcases d with e|e|e <;> rw [e] at m ⊢ <;> omega

theorem Failure.order (b : Failure G S) : 4 ≤ #S := by
  by_contra! l
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin 3) (by simp; omega)
  apply b.no
  refine ⟨fun x => if a : x ∈ S then f ⟨x,a⟩ else 0,?_⟩
  intro x i y j e
  simp only [dif_pos i,dif_pos j]
  exact f.injective.ne fun h => e.ne (congrArg Subtype.val h)

def hood (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)

theorem in_hood : y ∈ hood G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

theorem deg_sum (G : SimpleGraph V) (S : Finset V) :
    #(pairs G S) = ∑ x ∈ S, #(hood G S x) := by
  rw [card_eq_sum_card_fiberwise (s := pairs G S) (f := Prod.fst) (t := S)
    (fun p h => (mem_product.mp (mem_filter.mp h).1).1)]
  apply sum_congr rfl
  intro x i
  refine card_bij' (fun p _ => p.2) (fun y _ => (x,y)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨m,rfl⟩ := mem_filter.mp h
    exact in_hood.mpr (mem_pairs.mp m).2
  · intro y h
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨i,in_hood.mp h⟩,rfl⟩
  · rintro ⟨a,b⟩ h
    exact Prod.ext (mem_filter.mp h).2.symm rfl
  exact fun _ _ => rfl

theorem Proper.add_point {f : V → Fin 3} (p : Proper G (S.erase x) f)
    (c : Fin 3) (h : ∀ v ∈ hood G S x, f v ≠ c) :
    Proper G S (fun z => if z = x then c else f z) := by
  intro u a v b e
  dsimp only
  split <;> rename_i i <;> split <;> rename_i j
  · exact (e.ne (i.trans j.symm)).elim
  · subst u
    exact (h _ (in_hood.mpr ⟨b,e⟩)).symm
  · subst v
    exact h _ (in_hood.mpr ⟨a,e.symm⟩)
  exact p (mem_erase.mpr ⟨i,a⟩) (mem_erase.mpr ⟨j,b⟩) e

theorem available (A : Finset V) (f : V → Fin 3) (h : #(A.image f) < 3) :
    ∃ c : Fin 3, ∀ v ∈ A, f v ≠ c := by
  by_contra! k
  have e : A.image f = univ := eq_univ_of_forall fun i => mem_image.mpr (k i)
  rw [e,card_univ,Fintype.card_fin] at h
  exact lt_irrefl _ h

theorem Failure.min (b : Failure G S) (i : x ∈ S) : 3 ≤ #(hood G S x) := by
  by_contra! t
  obtain ⟨f,p⟩ := b.proper (erase_ssubset i)
  obtain ⟨c,h⟩ := available _ f (card_image_le.trans_lt t)
  exact b.no ⟨_,p.add_point c h⟩

end
end Xu.KY
