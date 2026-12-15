import XuGraph.Chapter03.ShortPlaneRoute
import XuGraph.Chapter03.MinorModels

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

variable {f : ℕ → V} {s : Links} {p r : List ℕ}

def piece (f : ℕ → V) (p : List ℕ) : Set V := {v | ∃ i ∈ p, f i = v}

def grows (s : Links) : List ℕ → Bool
  | [] => false
  | [_] => true
  | a :: b :: l => (b :: l).any (link s a) && grows s (b :: l)

def apart (p r : List ℕ) : Bool := p.all (fun x => !r.contains x)

def touches (s : Links) (p r : List ℕ) : Bool :=
  p.any (fun x => r.any (link s x))

theorem Known.branch (h : Known G f s) (b : grows s p) :
    (piece f p).Nonempty ∧ G.Joined (piece f p) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    have m : f a ∈ piece f (a :: p) := ⟨a,List.mem_cons_self,rfl⟩
    refine ⟨⟨_,m⟩,?_⟩
    cases p with
    | nil =>
      have e : piece f [a] = {f a} := by ext; simp [piece,eq_comm]
      rw [e]
      exact Joined.singleton G _
    | cons v l =>
      have e : piece f (a :: v :: l) = {f a} ∪ piece f (v :: l) := by
        ext w
        simp only [piece,mem_setOf_eq,List.mem_cons,mem_union,mem_singleton_iff]
        grind
      rw [grows,Bool.and_eq_true,List.any_eq_true] at b
      obtain ⟨⟨j,n,t⟩,k⟩ := b
      rw [e]
      exact (Joined.singleton G _).of_edge (ih k).2 ⟨_,rfl,_,⟨j,n,rfl⟩,h.linked t⟩

theorem Labelling.separated (l : Labelling n f) (a : below n p) (b : below n r) (e : apart p r) :
    Disjoint (piece f p) (piece f r) := by
  simp only [apart,List.all_eq_true,Bool.not_eq_true'] at e
  apply disjoint_left.mpr
  rintro _ ⟨i,m,rfl⟩ ⟨j,t,d⟩
  have q := l.one j (below_iff.mp b j t) i (below_iff.mp a i m) d
  have c := List.contains_iff_mem.mpr (show i ∈ r from q ▸ t)
  rw [e i m] at c
  contradiction

theorem Known.together (h : Known G f s) (a : touches s p r) :
    G.AdjSets (piece f p) (piece f r) := by
  simp only [touches,List.any_eq_true] at a
  obtain ⟨i,u,j,v,k⟩ := a
  exact ⟨_,⟨i,u,rfl⟩,_,⟨j,v,rfl⟩,h.linked k⟩

abbrev Part := Fin 3 → List ℕ

def triple (n : ℕ) (s : Links) (t : Part) := decide (∀ i, below n (t i) ∧ grows s (t i) ∧
  ∀ j : Fin 3, i ≠ j → apart (t i) (t j))

def model (n : ℕ) (s : Links) (a b : Part) :=
  triple n s a && triple n s b &&
    decide (∀ i j, apart (a i) (b j) ∧ touches s (a i) (b j))

variable {a b : Part}

theorem Labelling.parts (l : Labelling n f) (h : Known G f s) (t : triple n s a) :
    (∀ i, (piece f (a i)).Nonempty) ∧ (∀ i, G.Joined (piece f (a i))) ∧
    Pairwise (fun i j => Disjoint (piece f (a i)) (piece f (a j))) := by
  rw [triple,decide_eq_true_eq] at t
  exact ⟨fun i => (h.branch (t i).2.1).1,fun i => (h.branch (t i).2.1).2,
    fun i j d => l.separated (t i).1 (t j).1 ((t i).2.2 j d)⟩

theorem Labelling.wagner [Finite V] [Finite E] (l : Labelling n f) (h : Known G f s)
    (v : model n s a b) : ¬G.Planar := by
  rw [model,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨q,r⟩,e⟩ := v
  obtain ⟨na,ja,da⟩ := l.parts h q
  obtain ⟨nb,jb,db⟩ := l.parts h r
  rw [triple,decide_eq_true_eq] at q r
  have m := MinorModel.biclique_model na nb ja jb da db
    (fun i j => l.separated (q i).1 (r j).1 (e i j).1)
    (fun i j => h.together (e i j).2)
  exact fun p => p.no_wagner.2 (m.minor (biclique_simple _))

end ShortPlane

end Xu.UGraph
