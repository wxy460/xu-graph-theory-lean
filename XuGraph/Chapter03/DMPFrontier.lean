import XuGraph.Chapter03.DMPLabels

namespace Xu.DMP
open Set
open scoped Classical
variable {L : List Edge} {W : List Route} {p q : Route} {x y z : ℕ} {e : Edge}

def Known (W : List Route) (x : ℕ) := ∃ p ∈ W, p.head? = some x
def Front (L : List Edge) (x : ℕ) (p : Route) :=
  ∀ D : ℕ → Prop, D x → (∀ y ∈ p, ¬D y) → ∃ y z, D y ∧ ¬ D z ∧ edge y z ∈ graphSet L

def root (W : List Route) (x : ℕ) := W.find? fun p => p.head? == some x
def extendOne (W : List Route) (e : Edge) :=
  match root W e.1,root W e.2 with
  | some p,none => some (e.2 :: p)
  | none,some p => some (e.1 :: p)
  | _,_ => none

theorem root_none : root W x = none ↔ ¬ Known W x := by
  simp [root,List.find?_eq_none,Known]

theorem root_some (h : root W x = some p) : p ∈ W ∧ p.head? = some x :=
  ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp (List.find?_some (p := fun q : Route => q.head? == some x) h)⟩

theorem root_exists (h : Known W x) : ∃ p, root W x = some p := by
  cases u : root W x with
  | none => exact (root_none.mp u h).elim
  | some p => exact ⟨_,rfl⟩

theorem one_succeeds (h : edge y z ∈ graphSet L) (i : Known W y) (j : ¬Known W z) :
    ∃ e ∈ L, extendOne W e ≠ none := by
  obtain ⟨a,l,m⟩ := List.mem_map.mp h
  obtain ⟨p,b⟩ := root_exists i
  have c := root_none.mpr j
  refine ⟨a,l,?_⟩
  rcases eq_edge.mp m with ⟨u,v⟩|⟨u,v⟩ <;> simp [extendOne,u,v,b,c]

theorem no_find {α β : Type*} {l : List α} {f : α → Option β}
    (h : l.findSome? f = none) : ∀ e ∈ l, f e = none := by
  simpa using h

theorem grown (a : ∃ e ∈ L, extendOne W e ≠ none) :
    ∃ x y p, grow L W = some (y :: p) ∧ p ∈ W ∧ p.head? = some x ∧
      ¬Known W y ∧ edge y x ∈ graphSet L := by
  have eq : grow L W = L.findSome? (extendOne W) := rfl
  rw [eq]
  cases h : L.findSome? (extendOne W) with
  | none =>
    obtain ⟨e,i,w⟩ := a
    exact (w (no_find h _ i)).elim
  | some t =>
    obtain ⟨l,e,u,he,h1,_⟩ := List.findSome?_eq_some_iff.mp h
    have m : edge e.1 e.2 ∈ graphSet L :=
      List.mem_map.mpr ⟨e,by rw [he];simp,rfl⟩
    unfold extendOne at h1
    split at h1
    · rename_i b i j
      cases h1
      exact ⟨_,_,_,rfl,(root_some i).1,(root_some i).2,root_none.mp j,by rw [edge_symm];exact m⟩
    · rename_i b i j
      cases h1
      exact ⟨_,_,_,rfl,(root_some j).1,(root_some j).2,root_none.mp i,m⟩
    contradiction

noncomputable def pending (W : List Route) (L : List Edge) :=
  L.filter fun e => decide (¬(Known W e.1 ∧ Known W e.2))

theorem known_cons : Known ((y :: p) :: W) x ↔ x = y ∨ Known W x := by
  simp [Known,eq_comm]

theorem spent (i : Known W x) (j : ¬Known W y) (m : edge y x ∈ graphSet L) (p : Route) :
    (pending ((y :: p) :: W) L).length < (pending W L).length := by
  let f (e : Edge) := decide (¬(Known ((y :: p) :: W) e.1 ∧ Known ((y :: p) :: W) e.2))
  have t : pending ((y :: p) :: W) L = (pending W L).filter f := by
    unfold pending;rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    rw [Bool.eq_iff_iff]
    simp only [f,Bool.and_eq_true,decide_eq_true_eq,known_cons]
    tauto
  rw [t]
  obtain ⟨a,b,u⟩ := List.mem_map.mp m
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨a,?_⟩
  rcases eq_edge.mp u with ⟨v,w⟩|⟨v,w⟩ <;> simp [pending,f,v,w,b,i,j,known_cons]

end Xu.DMP
