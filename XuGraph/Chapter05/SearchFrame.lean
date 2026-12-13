import XuGraph.Chapter05.Ports
import XuGraph.Chapter05.AugmentMatch

namespace Xu.Hungarian
open Sum Alternation

structure Frame (X Y E : Type*) where
  S : Finset X
  T : Finset Y
  track : X → List E

variable {X Y E : Type*} (L : E → X) (R : E → Y)
    {M : Finset E} {A : List E} {U : Finset X} {D : Frame X Y E} {e f : E}

def start (U : Finset X) : Frame X Y E := ⟨U,∅,fun _ => []⟩

def Across (D : Frame X Y E) (e : E) := L e ∈ D.S ∧ R e ∉ D.T

def Closed (A : List E) (D : Frame X Y E) := ∀ e ∈ A, L e ∈ D.S → R e ∈ D.T

def Inside (D : Frame X Y E) (v : X ⊕ Y) :=
  v.elim (· ∈ D.S) (· ∈ D.T)

def extend [DecidableEq X] [DecidableEq Y] (D : Frame X Y E) (e f : E) : Frame X Y E :=
  ⟨insert (L f) D.S,insert (R e) D.T,
    Function.update D.track (L f) (f :: e :: D.track (L e))⟩

variable [Nonempty Y]

structure Valid (A : List E) (M : Finset E) (U : Finset X) (D : Frame X Y E) : Prop where
  free : (Ports.graph L R).FreeEdges M
  used : ∀ e ∈ M, e ∈ A
  size : D.S.card = U.card + D.T.card
  seeds : U ⊆ D.S
  paired : ∀ f ∈ M, L f ∈ D.S ↔ R f ∈ D.T
  right : ∀ y ∈ D.T, ∃ f ∈ M, R f = y
  paths : ∀ x ∈ D.S, ∃ r ∈ U, (Ports.graph L R).Unsaturated M (inl r) ∧
    ∃ p : (Ports.graph L R).Walk (inl x) (inl r), p.edges = D.track x ∧
      p.Simple ∧ Run (↑M) (↑M : Set E)ᶜ true true p.edges ∧
      (∀ v ∈ p.vertices, Inside D v) ∧ ∀ a ∈ p.edges, a ∈ A

variable {L R}

theorem init (h : (Ports.graph L R).FreeEdges M) (a : ∀ e ∈ M, e ∈ A)
    (u : ∀ e ∈ M, L e ∉ U) : Valid L R A M U (start U) := by
  refine ⟨h,a,by simp [start],Finset.Subset.refl _,?_,?_,?_⟩
  · intro e b
    simp [start,u e b]
  · simp [start]
  intro x hx
  refine ⟨x,hx,?_,.nil _,rfl,by simp [Chain.Simple,Chain.vertices],rfl,?_,by simp [Chain.edges]⟩
  · rintro ⟨e,m,i⟩
    simp [UGraph.Inc,Ports.graph] at i
    exact u e m (by rw [← i];exact hx)
  simp only [Chain.vertices,List.mem_singleton]
  rintro _ rfl
  exact hx

theorem Valid.fresh (v : Valid L R A M U D) (h : Across L R D e) :
    e ∉ M := fun t => h.2 ((v.paired e t).mp h.1)

theorem Valid.edge (v : Valid L R A M U D) (h : Across L R D e)
    (a : e ∈ A) :
    ∃ r ∈ U, (Ports.graph L R).Unsaturated M (inl r) ∧
      ∃ p : (Ports.graph L R).Walk (inr (R e)) (inl r),
        p.edges = e :: D.track (L e) ∧ p.Simple ∧ Run (↑M) (↑M : Set E)ᶜ false true p.edges ∧
        (∀ w ∈ p.vertices, w = inr (R e) ∨ Inside D w) ∧ ∀ b ∈ p.edges, b ∈ A := by
  obtain ⟨r,m,u,q,t,s,j,b,c⟩ := v.paths _ h.1
  refine ⟨r,m,u,.cons e Sym2.eq_swap q,congrArg (List.cons e) t,?_,⟨v.fresh h,j⟩,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun i => h.2 (b _ i),s⟩
  · intro w i
    exact (List.mem_cons.mp i).imp_right (b w)
  intro w i
  exact (List.mem_cons.mp i).elim (fun eq => eq ▸ a) (c w)

variable [DecidableEq X] [DecidableEq Y]

omit [Nonempty Y] in
theorem inside_extend {w} (i : Inside D w) : Inside (extend L R D e f) w := by
  cases w <;> exact Finset.mem_insert_of_mem i

theorem Valid.step (v : Valid L R A M U D) (h : Across L R D e)
    (a : e ∈ A) (m : f ∈ M) (j : R f = R e) : Valid L R A M U (extend L R D e f) := by
  have n : L f ∉ D.S := fun i => h.2 (j ▸ (v.paired f m).mp i)
  refine ⟨v.free,v.used,?_,v.seeds.trans (Finset.subset_insert _ _),?_,?_,?_⟩
  · simp [extend,Finset.card_insert_of_notMem n,Finset.card_insert_of_notMem h.2,v.size,
      Nat.add_assoc]
  · intro g mg
    have z : L g = L f ↔ R g = R e := by
      obtain ⟨il,ir⟩ := (Ports.free L R _).mp v.free
      refine ⟨fun eq => (congrArg R (il mg m eq)).trans j,fun eq =>
        congrArg L (ir mg m (eq.trans j.symm))⟩
    simp only [extend,Finset.mem_insert,z,v.paired g mg]
  · intro y i
    rcases Finset.mem_insert.mp i with rfl|o
    · exact ⟨_,m,j⟩
    exact v.right y o
  intro x i
  rcases Finset.mem_insert.mp i with rfl|i
  · obtain ⟨r,d,u,p,t,s,k,b,c⟩ := v.edge h a
    have l : (Ports.graph L R).step f (inl (L f)) (inr (R e)) := by rw [← j];rfl
    refine ⟨r,d,u,.cons f l p,?_,?_,⟨m,k⟩,?_,?_⟩
    · simp [Chain.edges,t,extend]
    · exact List.nodup_cons.mpr ⟨fun g => (b _ g).elim (by simp) (fun w => n w),s⟩
    · intro w g
      rcases List.mem_cons.mp g with rfl|g
      · exact Finset.mem_insert_self _ _
      rcases b w g with rfl|o
      · exact Finset.mem_insert_self _ _
      exact inside_extend o
    intro w g
    rcases List.mem_cons.mp g with rfl|g
    · exact v.used _ m
    exact c _ g
  obtain ⟨r,d,u,p,t,s,k,b,c⟩ := v.paths x i
  have ne : x ≠ L f := fun z => n (z ▸ i)
  exact ⟨r,d,u,p,by simp [extend,ne,t],s,k,fun w g => inside_extend (b w g),c⟩

end Xu.Hungarian
