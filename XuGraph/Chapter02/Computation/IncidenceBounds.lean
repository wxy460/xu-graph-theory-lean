import XuGraph.Chapter02.Computation.Incidence

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}
variable {L : LiteralTable} {x y : stations n m} {w : Valuation}
  {E : Type} {G : UGraph (stations n m) E} {U : Set (stations n m)}
open Set

def Realizes (G : UGraph (stations n m) E) (L : LiteralTable) :=
  ∀ x y, G.Adj x y ↔ incidence n m L x.val y.val

theorem Realizes.hub (e : Realizes G L) (j : Fin m) (b : Bool) :
    G.Adj (rootNode n m) (offer n j b) :=
  (e _ _).mpr ((incidence_iff root_mem j b).mpr (.inl rfl))

theorem Realizes.var (e : Realizes G L) (j k : Fin m) (b : Bool) :
    G.Adj (needVar n j) (offer n k b) ↔ j = k := by
  rw [e _ _,incidence_iff (variable_mem _) k b]
  have d : ¬m+1 ≤ j.val+1 := by omega
  simp [needVar,d,Fin.val_inj]

theorem Realizes.clause (e : Realizes G L) (i : Fin n) (j : Fin m) (b : Bool) :
    G.Adj (needClause m i) (offer n j b) ↔ L i.val j.val b := by
  rw [e _ _,incidence_iff (clause_mem _) j b]
  have d : m+1+i.val ≠ j.val+1 := by omega
  simp [needClause,d]

theorem Realizes.next (e : Realizes G L) (a : needs n m ⊆ U) (c : G.Joined U)
    (t : x ∈ needs n m) (r : x.val ≠ 0) :
    ∃ j b, offer n j b ∈ U ∧ G.Adj x (offer n j b) := by
  obtain ⟨i,_,y,hy,g,_,l⟩ := step_out (S := {x}) c (a t) (a root_mem) rfl
    (fun h => r (congrArg Fin.val (show rootNode n m = x from h).symm))
  change i = x at g
  subst i
  have h : y ∉ needs n m := by
    change ¬ y.val < places n m
    change x.val < places n m at t
    exact fun u => ((e _ _).mp l).elim (fun v => u.not_ge v.2.1) (fun v => t.not_ge v.2.1)
  obtain ⟨j,b,rfl⟩ := offers_all h
  exact ⟨j,b,hy,l⟩

theorem Realizes.assignment (e : Realizes G L) (a : needs n m ⊆ U) (c : G.Joined U)
    (b : U.ncard ≤ places n m + m) : ∃ w, U = chosenNodes n m w := by
  have h (j : Fin m) : ∃ d, offer n j d ∈ U := by
    obtain ⟨k,d,hk,p⟩ := e.next a c (variable_mem j) (Nat.succ_ne_zero _)
    exact ⟨d,by rwa [(e.var j k d).mp p]⟩
  choose f hf using h
  let w : Valuation := fun i => if h : i < m then f ⟨i,h⟩ else false
  refine ⟨w,(eq_of_subset_of_ncard_le (union_subset a ?_) (b.trans (chosen_size n m w).ge)).symm⟩
  rintro _ ⟨j,rfl⟩
  simpa [w,provider] using hf j

theorem Realizes.extract (e : Realizes G L)
    (c : G.Joined (chosenNodes n m w)) : Satisfied n m L w := by
  intro i hi
  let u := needClause m (⟨i,hi⟩ : Fin n)
  have a : u.val ≠ 0 := by simp [u,needClause]
  obtain ⟨j,b,hb,p⟩ := e.next (subset_union_left) c (clause_mem ⟨i,hi⟩) a
  obtain ⟨k,t⟩ := hb.resolve_left (offer_not _ _)
  obtain ⟨rfl,s⟩ := offer_inj t
  exact ⟨k.val,k.isLt,s.symm ▸ (e.clause ⟨i,hi⟩ k b).mp p⟩

theorem Realizes.connect (e : Realizes G L) (h : Satisfied n m L w) :
    G.Joined (chosenNodes n m w) := by
  intro P hp
  have chosenIn (j : Fin m) : provider n w j ∈ chosenNodes n m w := .inr (mem_range_self j)
  have toRoot (j : Fin m) : P (provider n w j) ↔ P (rootNode n m) :=
    (hp _ (.inl root_mem) _ (chosenIn j) (e.hub j (w j))).symm
  have allNodes (x) (t : x ∈ chosenNodes n m w) : P x ↔ P (rootNode n m) := by
    rcases t with t|⟨j,rfl⟩
    · rcases needs_cases t with rfl|⟨j,rfl⟩|⟨i,rfl⟩
      · rfl
      · exact (hp _ (.inl t) _ (chosenIn j) ((e.var j j _).mpr rfl)).trans (toRoot j)
      obtain ⟨k,hk,l⟩ := h i.val i.isLt
      let j : Fin m := ⟨k,hk⟩
      exact (hp _ (.inl t) _ (chosenIn j) ((e.clause i j _).mpr l)).trans (toRoot j)
    exact toRoot j
  exact fun x hx y hy => ((allNodes x hx).trans (allNodes y hy).symm).mp

theorem Realizes.equivalence (e : Realizes G L) :
    SmallConnection G (needs n m) (n+m+m) ↔ ∃ w, Satisfied n m L w := by
  rw [SmallConnection,show n+m+m+1 = places n m+m by unfold places;omega]
  constructor
  · rintro ⟨_,U,a,c,b⟩
    obtain ⟨w,rfl⟩ := e.assignment a c b
    exact ⟨w,e.extract c⟩
  rintro ⟨w,h⟩
  exact ⟨⟨_,root_mem⟩,_,subset_union_left,e.connect h,(chosen_size n m w).le⟩

end

end Xu.Complexity.Stack
