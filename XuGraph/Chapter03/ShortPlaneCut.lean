import XuGraph.Chapter03.ShortPlaneMinor

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

def side (n x y : ℕ) (p : List ℕ) (b : Bool) : List ℕ :=
  (List.range n).filter (fun i => decide (i ≠ x ∧ i ≠ y) && (p.contains i == b))

def options (n x y : ℕ) (p : List ℕ) : Links :=
  (side n x y p true).flatMap fun i => (side n x y p false).map (fun j => (i,j))

def splitOK (n x y : ℕ) (p : List ℕ) :=
  decide (x < n ∧ y < n) && !(side n x y p true).isEmpty && !(side n x y p false).isEmpty

variable {f : ℕ → V} {s : Links} {p : List ℕ} {b : Bool}

theorem mem_side : i ∈ side n x y p b ↔ i < n ∧ (i ≠ x ∧ i ≠ y) ∧ p.contains i = b := by
  simp [side]

theorem Labelling.off (l : Labelling n f) (ax : x < n) (ay : y < n)
    (m : i ∈ side n x y p b) : f i ∈ ({f x,f y} : Set V)ᶜ := by
  obtain ⟨h,⟨u,v⟩,_⟩ := mem_side.mp m
  rintro (a|a)
  · exact u (l.one i h x ax a)
  exact v (l.one i h y ay a)

theorem Labelling.cover (l : Labelling n f) {z : V} (m : z ∈ ({f x,f y} : Set V)ᶜ)
    (p : List ℕ) :
    z ∈ piece f (side n x y p true) ∨ z ∈ piece f (side n x y p false) := by
  obtain ⟨i,t,rfl⟩ := l.all z
  have q : i ≠ x ∧ i ≠ y := by
    constructor
    · rintro rfl; exact m (Or.inl rfl)
    rintro rfl; exact m (Or.inr rfl)
  cases e : p.contains i
  · exact .inr ⟨i,mem_side.mpr ⟨t,q,e⟩,rfl⟩
  exact .inl ⟨i,mem_side.mpr ⟨t,q,e⟩,rfl⟩

theorem Labelling.crossing [Fintype V] (l : Labelling n f) (t : G.ThreeConnected)
    (e : splitOK n x y p) :
    ∃ a ∈ options n x y p, G.Adj (f a.1) (f a.2) := by
  simp only [splitOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at e
  obtain ⟨⟨⟨ax,ay⟩,u⟩,v⟩ := e
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ u
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ v
  by_contra! h
  have step {a b : V} (m : b ∈ ({f x,f y} : Set V)ᶜ) (r : G.Adj a b)
      (q : a ∈ piece f (side n x y p true)) : b ∈ piece f (side n x y p true) := by
    apply (l.cover m p).resolve_right
    obtain ⟨w,s,rfl⟩ := q
    rintro ⟨z,d,rfl⟩
    exact h (w,z) (List.mem_flatMap.mpr ⟨w,s,List.mem_map.mpr ⟨z,d,rfl⟩⟩) r
  have visit := t.2.2.2 (f x) (f y) (fun v => v ∈ piece f (side n x y p true))
    (fun _ a _ b r => ⟨step b r,step a (G.adj_symm r)⟩)
    _ (l.off ax ay hi) _ (l.off ax ay hj) ⟨i,hi,rfl⟩
  obtain ⟨z,hz,r⟩ := visit
  have a := mem_side.mp hz
  have b := mem_side.mp hj
  have eq := l.one z a.1 j b.1 r
  have f' := a.2.2
  rw [eq,b.2.2] at f'
  contradiction

end ShortPlane

end Xu.UGraph
