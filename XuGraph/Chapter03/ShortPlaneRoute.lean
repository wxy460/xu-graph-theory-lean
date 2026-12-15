import XuGraph.Chapter03.NeighborCycles
import XuGraph.Chapter01.HamiltonDecision

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

abbrev Links := List (ℕ × ℕ)

structure Labelling (n : ℕ) (f : ℕ → V) : Prop where
  one : ∀ i < n, ∀ j < n, f i = f j → i = j
  all : ∀ x, ∃ i < n, f i = x

def Known (G : UGraph V E) (f : ℕ → V) (s : Links) :=
  ∀ e ∈ s, G.Adj (f e.1) (f e.2)

def link (s : Links) (a b : ℕ) := s.contains (a,b) || s.contains (b,a)

def below (n : ℕ) (p : List ℕ) := p.all (fun i => decide (i < n))

def steps (s : Links) (a b : ℕ) : List ℕ → Bool
  | [] => link s a b
  | v :: l => link s a v && steps s v b l

def tour (n : ℕ) (s : Links) (p : List ℕ) :=
  decide ((0 :: p).Nodup) && below n (0 :: p) &&
    (List.range n).all (fun i => (0 :: p).contains i) && steps s 0 0 p

variable {f : ℕ → V} {s : Links} {p : List ℕ}

theorem below_iff : below n p ↔ ∀ i ∈ p, i < n := by simp [below]

theorem Known.linked (r : Known G f s) (h : link s i j) : G.Adj (f i) (f j) := by
  simp only [link,Bool.or_eq_true,List.contains_iff_mem] at h
  exact h.elim (r _) fun a => G.adj_symm (r _ a)

theorem Known.follow (r : Known G f s) (w : steps s i j p) :
    ∃ x, ∃ q : Decision.Walk G.Adj (f i) x, q.vertices = (i :: p).map f ∧ G.Adj x (f j) := by
  induction p generalizing i with
  | nil => exact ⟨_,.nil _,rfl,r.linked w⟩
  | cons v p ih =>
    rw [steps,Bool.and_eq_true] at w
    obtain ⟨x,q,t,e⟩ := ih w.2
    exact ⟨x,.cons () (r.linked w.1) q,by simp [Chain.vertices,t],e⟩

theorem Labelling.tour [Fintype V] (l : Labelling n f) (r : Known G f s)
    (a : G.ThreeConnected) (h : ShortPlane.tour n s p) : G.Hamiltonian := by
  have low := a.1
  apply (Decision.undirected G (by omega)).mpr
  simp only [ShortPlane.tour,Bool.and_eq_true,decide_eq_true_eq,below_iff,List.all_eq_true,
    List.contains_iff_mem,List.mem_range] at h
  obtain ⟨⟨⟨nd,b⟩,all⟩,walk⟩ := h
  obtain ⟨y,q,e,t⟩ := r.follow walk
  refine ⟨_,y,⟨q,?_,?_⟩,t⟩
  · rw [Chain.Simple,e]
    exact List.Nodup.map_on (fun i hi j hj => l.one i (b i hi) j (b j hj)) nd
  intro v
  obtain ⟨i,u,rfl⟩ := l.all v
  rw [e]
  exact List.mem_map_of_mem (all i u)

end ShortPlane

end Xu.UGraph
