import XuGraph.Chapter03.ShortPlaneCut

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

inductive Evidence where
  | circle (p : List ℕ)
  | blocks (a b : Part)
  | split (x y : ℕ) (side : List ℕ) (children : List Evidence)

def each (g : Links → Evidence → Bool) (s : Links) : Links → List Evidence → Bool
  | [], [] => true
  | a :: u, t :: l => g (a :: s) t && each g s u l
  | _, _ => false

def accepts (n : ℕ) : ℕ → Links → Evidence → Bool
  | 0, _, _ => false
  | _+1, s, .circle p => tour n s p
  | _+1, s, .blocks a b => model n s a b
  | k+1, s, .split x y p l =>
      splitOK n x y p && each (accepts n k) s (options n x y p) l

theorem take_child {g : Links → Evidence → Bool} {s u : Links} {a : ℕ × ℕ} {l : List Evidence}
    (t : each g s u l) (h : a ∈ u) : ∃ v, g (a :: s) v := by
  induction u generalizing l with
  | nil => contradiction
  | cons b u ih =>
    cases l with
    | nil => contradiction
    | cons v w =>
      rw [each,Bool.and_eq_true] at t
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,t.1⟩
      exact ih t.2 h

variable [Fintype V] [Finite E] {s : Links} {f : ℕ → V} {q : Evidence}

theorem sound (l : Labelling n f) (c : G.ThreeConnected) (p : G.Planar)
    (r : Known G f s) (t : accepts n k s q) : G.Hamiltonian := by
  induction k generalizing s q with
  | zero => contradiction
  | succ k ih =>
    cases q with
    | circle v => exact l.tour r c t
    | blocks a b => exact (l.wagner r (a := a) (b := b) t p).elim
    | split x y u w =>
      rw [accepts,Bool.and_eq_true] at t
      obtain ⟨e,a,b⟩ := l.crossing c t.1
      obtain ⟨v,t⟩ := take_child t.2 a
      apply ih _ t
      intro j m
      rcases List.mem_cons.mp m with rfl|h
      · exact b
      exact r _ h

def frame (n : ℕ) : Links := (1,n-1) :: ((List.range (n-1)).map fun i => (i,i+1))

def Checked (n : ℕ) := ∃ k q, accepts n k (frame n) q

theorem Checked.results (b : Checked n) (l : Labelling n f) (c : G.ThreeConnected)
    (p : G.Planar) (r : Known G f (frame n)) : G.Hamiltonian := by
  obtain ⟨_,_,a⟩ := b
  exact sound l c p r a

end ShortPlane

end Xu.UGraph
