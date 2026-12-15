import XuGraph.Chapter04.AxisDegrees

namespace Xu.Tiling
open Finset LevelSearch LevelSearch.Reduced
noncomputable section
namespace Squared
variable {E : Type} [Fintype E] {R : Squared E} {n m : ℕ} {keep : Bands → Bool}

theorem oriented_levels (o : R.faces) (a : R.Perfect) (k : R.order = m)
    (w : ∀ i, (R.tile i).side < R.width) (h : ∀ i, (R.tile i).side < R.height)
    (r : ∀ j, 0 < j → 3 * (j-1) + 4 ≤ 2*m → j+1 = #R.heights → Found keep m j) :
    ∃ B, keep B ∧ ∃ d, R.Projection B d := by
  classical
  letI : Fintype (Set.range R.ordinate) := Fintype.ofFinite _
  obtain ⟨u,v⟩ := R.levels.terminals w
  obtain ⟨n,g⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := Set.range R.ordinate)).ne'
  let f := (Fintype.orderIsoFinOfCardEq (Set.range R.ordinate) g).symm
  have s : StrictMono R.levels.y := fun _ _ b => b
  have pf := R.levels.profile f a s k u v
  have ne := f.injective.ne R.levels.distinct
  obtain ⟨b,c⟩ := R.levels.position_endpoints f s
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => ne (Fin.ext (b.trans (c.trans e).symm))
  have results := r _ pos (pf.bound_levels pos) (g.symm.trans R.heights_size)
  let L := R.levels
  obtain ⟨t,v,p,dq⟩ := arrange pf pos (L.missing_edge f s h) (R.touches L f a s pf o)
  obtain ⟨z,b⟩ := results _ v (labels_length pf dq) (labels_bounded pf.toPlausible dq)
  obtain ⟨l,j⟩ := L.ends f s
  have e : 0 < L.positions f n := j.symm ▸ R.tiling.tall
  obtain ⟨d,u⟩ := recover pf.toPlausible dq b (L.harmonic f a s) l e
  have ad := suitable pf.toPlausible dq u (monotone_pos (L.y_ordered f s)) (L.different f a)
  exact ⟨_,b.keep_if ad,d,L.reduced_projection f a s dq u⟩

end Squared
end
end Xu.Tiling

namespace Xu.Tiling.LevelSearch.AxisIndex
open Finset
variable {a b : Bands} {i j k m n c d : ℕ}

open Squared Reduced
variable {R : Squared (Fin n)} {I : Index}

def Oriented (I : Index) (n m : ℕ) := ∀ j, 0 < j → 3*(j-1)+4 ≤ 2*n → Found (allow n m I) n j

theorem orientation (o : R.faces) (l : 3 ≤ n) (h : Oriented I n m) (p : R.Perfect) (s : R.Simple) :
    ∃ b, allow n m I b ∧ ∃ d, R.Projection b d :=
  R.oriented_levels o p (by simp [order]) (side_lt_of_simple s (by simpa [order] using l))
    (side_lt_of_simple (R := R.swap) (R.swap_simple s) (by simpa [order] using l))
    (fun j u v _ => h j u v)

theorem front (o : R.faces) (y₀ : R.swap.faces) (l : 3 ≤ n) (h : Oriented I n m) (t : Cleared I n k m)
    (p : R.Perfect) (s : R.Simple) (wide : R.height ≤ R.width) :
    ∃ i : Fin k, (row n (I.codes i)).Named R := by
  obtain ⟨a,x,u,g⟩ := orientation o l h p s
  obtain ⟨b,y,v,f⟩ := orientation (R := R.swap) y₀ l h p (R.swap_simple s)
  obtain ⟨i,a₁,a₂⟩ := select (from_axis g).1 (from_axis f).1 (g.compatible f)
    (f.compatible (R := R.swap) g) ((from_axis g).2.1 wide) ((from_axis f).2.2 wide) x y
  have r := describe p g f a₁ a₂
  have z : i.val < k := lt_of_not_ge fun e => t i e i.isLt (boxes r s)
  exact ⟨⟨i,z⟩,r⟩

def Represents (T : Template n) (R : Squared (Fin n)) :=
  ∃ V, R.Similar V ∧ T.Named V

theorem covers_front (l : 3 ≤ n) (h : Oriented I n m) (t : Cleared I n k m)
    (p : R.Perfect) (s : R.Simple) : ∃ i : Fin k, Represents (row n (I.codes i)) R := by
  obtain ⟨V,eq,f,g,u⟩ := R.orient_both
  obtain ⟨i,a⟩ := front f g l h t (eq.perfect p) (eq.simple_iff.mp s) u
  exact ⟨i,V,eq,a⟩

theorem Represents.agree {T : Template n} {S : Squared (Fin n)}
    (a : Represents T R) (b : Represents T S) : R.Similar S := by
  obtain ⟨V,x,h⟩ := a
  obtain ⟨W,y,g⟩ := b
  exact (x.trans (h.similar g)).trans y.symm

theorem oriented_count (l : 3 ≤ n) (h : Oriented I n m) (t : Cleared I n k m) (b : Frame.AtLeast n k) :
    Squared.Count n k (fun R => R.Perfect ∧ R.Simple) := by
  obtain ⟨f,g,v⟩ := b
  choose j hj using fun i => covers_front l h t (g i).1 (g i).2.1
  have ij : Function.Injective j := by
    intro x y z
    apply v
    have a := hj x
    rw [z] at a
    exact Represents.agree a (hj y)
  refine ⟨f,fun i => ⟨(g i).1,(g i).2.1⟩,v,?_⟩
  rintro R ⟨p,s⟩
  obtain ⟨i,u⟩ := covers_front l h t p s
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective ij i
  exact ⟨y,Represents.agree u (hj y)⟩

end Xu.Tiling.LevelSearch.AxisIndex
