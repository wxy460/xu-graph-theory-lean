import XuGraph.Chapter05.Ports

namespace Xu.MatrixCover
open Set
variable {X Y : Type*} (A : Matrix X Y (Fin 2))

abbrev OneCells := {p : X × Y // A p.1 p.2 = 1}

def row (p : OneCells A) := p.val.1
def col (p : OneCells A) := p.val.2

def Independent (M : Set (OneCells A)) := InjOn (row A) M ∧ InjOn (col A) M

def Lines (T : Set (X ⊕ Y)) :=
  ∀ x y, A x y = 1 → Sum.inl x ∈ T ∨ Sum.inr y ∈ T

theorem hit_iff [Nonempty Y] (T : Set (X ⊕ Y)) :
    (Ports.graph (row A) (col A)).Hits T ↔ Lines A T := by
  rw [Ports.hits]
  exact ⟨fun h x y a => h ⟨(x,y),a⟩,fun h p => h _ _ p.property⟩

variable [Finite X] [Finite Y]

theorem bound {M : Set (OneCells A)} {T : Set (X ⊕ Y)}
    (i : Independent A M) (l : Lines A T) : M.ncard ≤ T.ncard := by
  cases isEmpty_or_nonempty Y
  · simp [eq_empty_of_forall_notMem (s := M) (fun p _ => isEmptyElim p.val.2)]
  exact ((Ports.free _ _ _).mpr i).weak ((hit_iff A T).mpr l)

theorem equal_pair : ∃ M T, Independent A M ∧ Lines A T ∧ M.ncard = T.ncard := by
  rcases isEmpty_or_nonempty (OneCells A) with z|⟨⟨p⟩⟩
  · exact ⟨∅,∅,⟨injOn_empty _,injOn_empty _⟩,fun x y a => isEmptyElim
      (⟨(x,y),a⟩ : OneCells A),by simp⟩
  haveI : Nonempty X := ⟨p.val.1⟩
  haveI : Nonempty Y := ⟨p.val.2⟩
  obtain ⟨M,T,m,t,e,_⟩ := (Ports.sides (row A) (col A)).from_menger
  exact ⟨M,T,(Ports.free _ _ _).mp m,(hit_iff A T).mp t,e⟩

theorem konig : ∃ k : ℕ, IsGreatest {n | ∃ M, Independent A M ∧ M.ncard = n} k ∧
    IsLeast {n | ∃ T, Lines A T ∧ T.ncard = n} k := by
  obtain ⟨M,T,i,l,e⟩ := equal_pair A
  refine ⟨M.ncard,⟨⟨M,i,rfl⟩,?_⟩,⟨⟨T,l,e.symm⟩,?_⟩⟩
  · rintro _ ⟨N,j,rfl⟩
    exact (bound A j l).trans_eq e.symm
  rintro _ ⟨U,u,rfl⟩
  exact bound A i u

end Xu.MatrixCover
