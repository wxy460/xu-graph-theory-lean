import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.PermutationMatrices

namespace Xu

namespace MatrixBlocks
variable {V E K : Type*}

def Two (R : V → V → Prop) (test : Bool → Bool → Prop) :=
  ∃ f : V → Bool, Function.Surjective f ∧ ∀ x y, R x y → test (f x) (f y)

def Square (A : Matrix V V ℕ) (test : Bool → Bool → Prop) :=
  ∃ f : V → Bool, Function.Surjective f ∧ ∀ i j, ¬test (f i) (f j) → A i j = 0

def Diagonal [Zero K] (M : Matrix V E K) :=
  ∃ f : V → Bool, Function.Surjective f ∧ ∃ g : E → Bool, ∀ x e, M x e ≠ 0 → f x = g e

def group (f : V → Bool) : ({x // f x = false} ⊕ {x // f x ≠ false}) ≃ V :=
  Equiv.sumCompl _

theorem grouping [Zero K] (M : Matrix V E K) (h : Diagonal M) :
    ∃ f : V → Bool, Function.Surjective f ∧ ∃ g : E → Bool,
      (∀ x e, (M.submatrix (group f) (group g)) (.inl x) (.inr e) = 0) ∧
      (∀ x e, (M.submatrix (group f) (group g)) (.inr x) (.inl e) = 0) := by
  obtain ⟨f,hf,g,k⟩ := h
  refine ⟨f,hf,g,fun x e => ?_,fun x e => ?_⟩
  · change M x.val e.val = 0
    exact Classical.byContradiction fun m => e.property ((k _ _ m).symm.trans x.property)
  change M x.val e.val = 0
  exact Classical.byContradiction fun m => x.property ((k _ _ m).trans e.property)

theorem square_iff {R : V → V → Prop} {A : Matrix V V ℕ}
    (h : ∀ x y, 0 < A x y ↔ R x y) (t : Bool → Bool → Prop) :
    Square A t ↔ Two R t := by
  constructor
  · rintro ⟨f,hf,k⟩
    exact ⟨f,hf,fun x y a => Classical.byContradiction fun n =>
      ((h x y).mpr a).ne' (k x y n)⟩
  rintro ⟨f,hf,k⟩
  exact ⟨f,hf,fun x y n => Nat.eq_zero_of_not_pos fun p => n (k x y ((h _ _).mp p))⟩

theorem reducible (R : V → V → Prop) :
    Two R (· ≤ ·) ↔ ¬∀ x y, Relation.ReflTransGen R x y := by
  classical
  constructor
  · rintro ⟨f,hf,k⟩ h
    obtain ⟨x,hx⟩ := hf true
    obtain ⟨y,hy⟩ := hf false
    have m (x y) (p : Relation.ReflTransGen R x y) : f x ≤ f y := by
      induction p with
      | refl => exact le_rfl
      | tail _ a ih => exact ih.trans (k _ _ a)
    have e := m _ _ (h x y)
    rw [hx,hy] at e
    exact (by decide : ¬true ≤ false) e
  intro h
  push Not at h
  obtain ⟨x,y,p⟩ := h
  refine ⟨fun u => decide (Relation.ReflTransGen R x u),?_,?_⟩
  · rintro (_|_)
    · exact ⟨y,decide_eq_false p⟩
    exact ⟨x,decide_eq_true .refl⟩
  intro a b e
  by_cases k : Relation.ReflTransGen R x a
  · simp [k,k.tail e]
  simp [k]

theorem separated {R : V → V → Prop} (sym : ∀ x y, R x y → R y x) :
    Two R Eq ↔ ¬∀ x y, Relation.ReflTransGen R x y := by
  rw [← reducible]
  constructor
  · rintro ⟨f,onto,k⟩
    exact ⟨f,onto,fun x y r => (k x y r).le⟩
  rintro ⟨f,onto,k⟩
  exact ⟨f,onto,fun x y r => le_antisymm (k _ _ r) (k _ _ (sym _ _ r))⟩

theorem symmetrize {R S : V → V → Prop} (h : ∀ x y, S x y ↔ R x y ∨ R y x)
    {t : Bool → Bool → Prop} (sym : ∀ a b, t a b → t b a) : Two R t ↔ Two S t := by
  constructor
  · rintro ⟨f,hf,k⟩
    exact ⟨f,hf,fun x y a => ((h _ _).mp a).elim (k x y) (fun r => sym _ _ (k y x r))⟩
  rintro ⟨f,hf,k⟩
  exact ⟨f,hf,fun x y r => k _ _ ((h x y).mpr (.inl r))⟩

theorem permutation [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) (t : Bool → Bool → Prop)
    (h : Square A t) :
    ∃ f : V → Bool, Function.Surjective f ∧
      ∀ i j, ¬t (f (group f i)) (f (group f j)) →
        (permMatrix ℕ (group f) * A * permMatrix ℕ (group f).symm) i j = 0 := by
  obtain ⟨f,onto,z⟩ := h
  refine ⟨f,onto,fun i j n => ?_⟩
  rw [perm_right,perm_left]
  exact z _ _ n

end MatrixBlocks

open MatrixBlocks
variable {V E : Type*} [DecidableEq V] (G : UGraph V E) (D : DGraph V E)

theorem UGraph.incidence_blocks : Diagonal G.incidence ↔ G.Disconnected := by
  rw [Disconnected,Connected,← separated (fun _ _ => G.adj_symm)]
  constructor
  · rintro ⟨f,onto,g,k⟩
    refine ⟨f,onto,?_⟩
    rintro x y ⟨e,m⟩
    exact (k x e (by simp [incidence,m])).trans (k y e (by simp [incidence,m])).symm
  rintro ⟨f,onto,k⟩
  refine ⟨f,onto,fun e => f (G.ends e).out.1,?_⟩
  intro x e n
  have edge : G.ends e = s((G.ends e).out.1,(G.ends e).out.2) := (G.ends e).out_eq.symm
  have m : x ∈ G.ends e := by simpa [incidence] using n
  rw [edge] at m
  rcases Sym2.mem_iff.mp m with h|h
  · exact congrArg f h
  exact (congrArg f h).trans (k _ _ ⟨e,edge⟩).symm

theorem DGraph.incidence_blocks : Diagonal D.incidence ↔ D.Disconnected := by
  rw [Disconnected,Connected,← separated (R := D.Adj) (fun _ _ => Or.symm)]
  constructor
  · rintro ⟨f,onto,g,k⟩
    have step (x y) (m : D.Arc x y) : f x = f y := by
      obtain ⟨e,a⟩ := m
      by_cases eq : x = y
      · exact congrArg f eq
      exact (k x e (by simp [incidence,tail,head,a,Ne.symm eq])).trans
        (k y e (by simp [incidence,tail,head,a,eq])).symm
    exact ⟨f,onto,fun x y h => h.elim (step x y) (fun m => (step y x m).symm)⟩
  rintro ⟨f,onto,k⟩
  refine ⟨f,onto,fun e => f (D.tail e),?_⟩
  intro x e m
  by_cases a : D.tail e = x
  · exact congrArg f a.symm
  by_cases b : D.head e = x
  · subst x
    exact k _ _ (.inr ⟨e,rfl⟩)
  simp [incidence,a,b] at m

variable [Fintype E]

theorem UGraph.adj_bipartite : Square G.adjMatrix (· ≠ ·) ↔ G.Bipartite :=
  square_iff G.adj_pos _

theorem UGraph.adj_disconnected : Square G.adjMatrix Eq ↔ G.Disconnected :=
  (square_iff G.adj_pos _).trans (separated (fun _ _ => G.adj_symm))

theorem DGraph.adj_bipartite : Square D.adjMatrix (· ≠ ·) ↔ D.Bipartite :=
  (square_iff D.adj_pos _).trans (symmetrize D.underlying_adj (fun _ _ h => Ne.symm h))

theorem DGraph.adj_disconnected : Square D.adjMatrix Eq ↔ D.Disconnected :=
  (square_iff D.adj_pos _).trans ((symmetrize D.underlying_adj (fun _ _ => Eq.symm)).trans
    ((separated (fun _ _ => D.underlying.adj_symm)).trans (not_congr D.connected_underlying.symm)))

theorem DGraph.adj_reducible : Square D.adjMatrix (· ≤ ·) ↔ ¬D.Strong :=
  (square_iff D.adj_pos _).trans (reducible _)

end Xu
