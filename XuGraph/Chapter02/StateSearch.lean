import XuGraph.Chapter01.Distance

namespace Xu.StateSearch
variable {S : Type*} (moves : S → List S) {root x y : S} {L : List (S × ℕ)} {n : ℕ}

def transition (e : S × S) (a b : S) := e = (a,b) ∧ b ∈ moves a

noncomputable def distance (a b) := Chain.distance (transition moves) a b

def Certificate (root : S) (L : List (S × ℕ)) :=
  (root,0) ∈ L ∧
  (∀ a ∈ L, ∀ b ∈ moves a.1, ∃ c ∈ L, c.1 = b ∧ c.2 ≤ a.2+1) ∧
  (∀ a ∈ L, (a.1 = root ∧ a.2 = 0) ∨ ∃ c ∈ L, a.1 ∈ moves c.1 ∧ a.2 = c.2+1) ∧
  (∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2)

theorem lower (t : Certificate moves root L) (p : Chain (transition moves) x y)
    (m : (x,n) ∈ L) : ∃ k, (y,k) ∈ L ∧ k ≤ n+p.length := by
  induction p generalizing n with
  | nil => exact ⟨_,m,le_rfl⟩
  | @cons u v z e a p ih =>
    obtain ⟨⟨i,k⟩,b,rfl,l⟩ := t.2.1 (u,n) m v a.2
    obtain ⟨j,q,h⟩ := ih b
    refine ⟨j,q,?_⟩
    change k ≤ n+1 at l
    change j ≤ n + (p.length+1)
    omega

theorem upper (t : Certificate moves root L) (m : (x,n) ∈ L) :
    ∃ p : Chain (transition moves) root x, p.length = n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases t.2.2.1 (x,n) m with ⟨rfl,rfl⟩|⟨⟨y,k⟩,a,b,eq⟩
    · exact ⟨.nil _,rfl⟩
    change n = k+1 at eq
    obtain ⟨p,h⟩ := ih k (by omega) a
    refine ⟨p.snoc (y,x) ⟨rfl,b⟩,?_⟩
    have l := (p.snoc (y,x) (show transition moves (y,x) y x from ⟨rfl,b⟩)).length_vertices
    rw [Chain.snoc_vertices,List.length_append,p.length_vertices,List.length_singleton] at l
    omega

theorem exact_distance (t : Certificate moves root L) (m : (x,n) ∈ L) :
    distance moves root x = n := by
  obtain ⟨p,h⟩ := upper moves t m
  refine le_antisymm (by rw [← h];exact p.distance_le) (le_iInf fun q => ?_)
  obtain ⟨k,l,b⟩ := lower moves t q t.1
  have eq : k = n := t.2.2.2 _ l _ m rfl
  exact ENat.coe_le_coe.mpr (by omega)

theorem reachable (t : Certificate moves root L) :
    Relation.ReflTransGen (fun a b => b ∈ moves a) root x ↔ ∃ k, (x,k) ∈ L := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,t.1⟩
    | @tail u v _ a ih =>
      obtain ⟨n,m⟩ := ih
      obtain ⟨⟨i,k⟩,z,rfl,_⟩ := t.2.1 (u,n) m v a
      exact ⟨k,z⟩
  rintro ⟨n,m⟩
  obtain ⟨p,_⟩ := upper moves t m
  exact Relation.ReflTransGen.mono (r := fun a b => ∃ e, transition moves e a b)
    (fun _ _ ⟨_,a⟩ => a.2) p.reach

theorem impossible (t : Certificate moves root L) {goal : S → Prop}
    (miss : ∀ a ∈ L, ¬goal a.1) :
    ¬∃ y, goal y ∧ Relation.ReflTransGen (fun a b => b ∈ moves a) root y := by
  rintro ⟨y,g,h⟩
  obtain ⟨k,m⟩ := (reachable moves t).mp h
  exact miss (y,k) m g

variable [DecidableEq S]

def follows (moves : S → List S) (x : S) (l : List S) (y : S) : Bool :=
  match l with
  | [] => decide (x = y)
  | z::zs => decide (z ∈ moves x) && follows moves z zs y

theorem listed (l : List S) (h : follows moves x l y) :
    ∃ p : Chain (transition moves) x y, p.vertices = x :: l := by
  induction l generalizing x with
  | nil =>
    simp [follows] at h
    subst x
    exact ⟨.nil _,rfl⟩
  | cons z l ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨p,e⟩ := ih h.2
    exact ⟨.cons (x,z) ⟨rfl,h.1⟩ p,congrArg (List.cons x) e⟩

theorem optimal (t : Certificate moves root L) (l : List S)
    (h : follows moves root l y) (m : (y,l.length) ∈ L) :
    ∃ p : Chain (transition moves) root y, p.vertices = root :: l ∧ p.Shortest := by
  obtain ⟨p,e⟩ := listed moves l h
  have len := p.length_vertices
  rw [e,List.length_cons] at len
  have eq : (p.length : ℕ∞) = Chain.distance (transition moves) root y := by
    rw [← Nat.add_right_cancel len]
    exact (exact_distance moves t m).symm
  have simple := p.shortest_simple eq
  refine ⟨p,e,p.simple_path (ends := fun a => s(a.1,a.2)) ?_ simple,eq⟩
  rintro _ _ _ ⟨rfl,_⟩
  rfl

end Xu.StateSearch
