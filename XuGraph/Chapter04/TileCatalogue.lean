import XuGraph.Chapter04.TileSimilarity

namespace Xu.Tiling
open Finset LevelSearch
namespace Template
variable {n m : ℕ} {a b : Bands} {d e : ℝ} {I : Type} [Fintype I] {R : Squared I}
def widthAt (P : Template n) (s : Bool) := if s then P.height else P.width

def agrees (P Q : Template n) (s : Bool) :=
  P.widthAt s * Q.height == P.widthAt (!s) * Q.width &&
    (List.finRange n).all fun i => (List.finRange n).any fun j =>
      (P.piece i).s * Q.width == (Q.piece j).s * P.widthAt s

theorem proportions {P Q : Template n} {t : P.Good} {u : Q.Good} {l : 2 ≤ n}
    (h : (P.rectangle t l).Similar (Q.rectangle u l)) : ∃ s, P.agrees Q s := by
  obtain ⟨k,s,lr,ud,f,_,w,z,v⟩ := h
  change (Q.width : ℝ) = k * (if s then ↑P.height else ↑P.width) at w
  change (Q.height : ℝ) = k * (if s then ↑P.width else ↑P.height) at z
  have a : (Q.width : ℝ) = k * (P.widthAt s : ℝ) := by simpa only [widthAt,Nat.cast_ite] using w
  have b : (Q.height : ℝ) = k * (P.widthAt (!s) : ℝ) := by
    cases s <;> simpa [widthAt] using z
  refine ⟨s,?_⟩
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true]
  constructor
  · have m : (P.widthAt s : ℝ) * Q.height = (P.widthAt (!s) : ℝ) * Q.width := by
      rw [a,b];ring
    exact_mod_cast m
  intro i _
  have r : ((Q.piece (f i)).s : ℝ) = k * (P.piece i).s := by
    simpa only [apply_ite Tile.side,Tile.swap,ite_self,rectangle,fromGrid,Piece.tile] using (v i).1
  have m : ((P.piece i).s : ℝ) * Q.width = ((Q.piece (f i)).s : ℝ) * P.widthAt s := by
    rw [r,a];ring
  exact ⟨f i,List.mem_finRange _,by exact_mod_cast m⟩

def distinguish (T : Fin m → Template n) :=
  (List.finRange m).all fun i => (List.finRange m).all fun j =>
    i == j || (!((T i).agrees (T j) false) && !((T i).agrees (T j) true))

def motions : List Motion :=
  [false,true].flatMap fun s =>
    [false,true].flatMap fun l => [false,true].map fun u => ⟨s,l,u⟩

def combine (T : Fin m → Template n) (y x : List Bands) :=
  y.all fun v => x.all fun w => !compatible v w ||
    (List.finRange m).any fun i => motions.any fun f => (T i).covers f v w

theorem locate {T : Fin m → Template n} {C D : List Bands} (p : R.Perfect)
    (sz : R.order = n) (t : ∀ i, (T i).Good) (l : 2 ≤ n)
    (c : combine T C D) (av : a ∈ C) (bv : b ∈ D)
    (h : R.Projection a d) (g : R.swap.Projection b e) :
    ∃ i, R.Similar ((T i).rectangle (t i) l) := by
  simp only [combine,List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at c
  obtain s|⟨i,_,f,_,k⟩ := c a av b bv
  · simp [h.compatible g] at s
  exact ⟨i,similar p sz h g k _ _⟩

theorem classify {T : Fin m → Template n} {C : List Bands} (t : ∀ i, (T i).Good)
    (l : 2 ≤ n) (s : distinguish T) (c : combine T C C)
    (proj : ∀ A : Squared (Fin n), A.Perfect → A.Simple → ∃ b ∈ C, ∃ d, A.Projection b d) :
    Squared.Count n m (fun A => A.Perfect ∧ A.Simple) := by
  refine ⟨fun i => (T i).rectangle (t i) l,fun i => certified (t i) l,?_,?_⟩
  · intro i j h
    obtain ⟨z,e⟩ := proportions h
    simp only [distinguish,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at s
    rcases s i (List.mem_finRange i) j (List.mem_finRange j) with k|k
    · exact k
    cases z
    · simp [e] at k
    simp [e] at k
  rintro R ⟨p,q⟩
  obtain ⟨a,r,d,h⟩ := proj R p q
  obtain ⟨b,w,e,g⟩ := proj R.swap p (R.swap_simple q)
  exact locate p (by simp [Squared.order]) t l c r w h g

end Template

end Xu.Tiling
