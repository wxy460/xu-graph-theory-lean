import XuGraph.Chapter04.StripComponents
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.Tiling.Squared.Wiring
open Finset
noncomputable section
variable {E V : Type*} [Fintype E] {R : Squared E} (L : R.Wiring V) [DecidableEq V]

theorem no_terminals {v : V} (s : v ≠ L.source) (t : v ≠ L.sink) (x : ℝ) :
    L.flux univ x v = 0 := by
  change ∑ i, L.sign v (some i) * R.bandX (some i) x = 0
  rw [L.vertical_balance]
  change ((if L.source = v then (1 : ℝ) else 0) - (if L.sink = v then 1 else 0)) * _ = 0
  simp [s.symm,t.symm]

theorem sign_zero {v : V} {i} (n : ¬L.graph.Inc i v) : L.sign v (some i) = 0 := by
  change (if L.graph.tail i = v then (1 : ℝ) else 0) - (if L.graph.head i = v then 1 else 0) = 0
  simp [show L.graph.tail i ≠ v from fun t => n (.inl t),
    show L.graph.head i ≠ v from fun t => n (.inr t)]

theorem incident_flux {S : Finset E} {v : V} (s : v ≠ L.source) (t : v ≠ L.sink)
    (all : ∀ i, L.graph.Inc i v → i ∈ S) (x) : L.flux S x v = 0 := by
  rw [← L.no_terminals s t x]
  apply sum_subset (subset_univ S)
  intro i _ d
  rw [L.sign_zero (mt (all i) d),zero_mul]

theorem incident_overlap {S : Finset E} {v : V} (s : v ≠ L.source) (t : v ≠ L.sink)
    (all : ∀ i, L.graph.Inc i v → i ∈ S) : R.Overlap S := by
  obtain ⟨i,hi⟩ := L.outgoing t
  have mi := all i (.inl hi)
  have n : L.graph.head i ≠ v := fun e => (L.increasing i).ne (congrArg _ (hi.trans e.symm))
  have eq := L.incident_flux s t all (R.tile i).left
  by_contra f
  rw [flux,sum_eq_single_of_mem i mi] at eq
  · have one : L.sign v (some i) = 1 := by
      change (if L.graph.tail i = v then (1 : ℝ) else 0) - (if L.graph.head i = v then 1 else 0) = 1
      simp [hi,n]
    rw [one,((R.tile i).corner (R.side_pos i)).1,one_mul] at eq
    exact one_ne_zero eq
  intro j mj d
  refine mul_eq_zero_of_right _ ?_
  rw [Tile.X,band_eq (R.above_left j).2.le,if_neg]
  exact fun k => f ⟨i,mi,j,mj,d.symm,_,R.above_left i,k⟩

omit [DecidableEq V] in
theorem edge (i : E) : L.augmented.Adj (L.graph.tail i) (L.graph.head i) := ⟨some i,rfl⟩

omit [DecidableEq V] in
theorem adjacent {x y : V} (h : L.graph.Adj x y) : L.augmented.Adj x y := by
  rcases h with ⟨i,e⟩|⟨i,e⟩
  · simpa only [DGraph.tail,DGraph.head,e] using L.edge i
  exact L.augmented.adj_symm (by simpa only [DGraph.tail,DGraph.head,e] using L.edge i)

variable [Fintype V]

omit [DecidableEq V] in
theorem augmented_connected : L.augmented.Connected := by
  classical
  intro x y
  have h := L.connected x y
  induction h with
  | refl => exact .refl
  | tail _ a ih => exact .tail ih (L.adjacent a)

theorem covered {u v : V} (h : R.Simple) {S : Finset E} (o : R.Overlap S)
    (k : ∀ w, w ≠ u → w ≠ v → ∀ x, L.flux S x w = 0) : S = univ := by
  by_contra n
  have b := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,n⟩
  obtain ⟨i,m,_⟩ := id o
  rcases le_total (L.y u) (L.y v) with e|e
  · exact h (R.overlap_compound b (L.two_strip ⟨i,m⟩ k e) o)
  exact h (R.overlap_compound b (L.two_strip ⟨i,m⟩ (fun w a b => k w b a) e) o)

theorem exclude_side {u v : V} (h : R.Simple)
    (A : V → Prop) (s : ¬ A L.source) (t : ¬ A L.sink) (ne : ∃ x, A x)
    (spread : ∀ i w, w ≠ u → w ≠ v → L.graph.Inc i w →
      (A (L.graph.tail i) ∨ A (L.graph.head i)) → A w) (i : E) :
    A (L.graph.tail i) ∨ A (L.graph.head i) := by
  classical
  let S := univ.filter fun j => A (L.graph.tail j) ∨ A (L.graph.head j)
  have use (w) (a : A w) (j) (m : L.graph.Inc j w) : j ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases m with rfl|rfl
    · exact .inl a
    exact .inr a
  obtain ⟨w,p⟩ := ne
  have n (z) (a : A z) : z ≠ L.source ∧ z ≠ L.sink :=
    ⟨fun e => s (e ▸ a),fun e => t (e ▸ a)⟩
  have o := L.incident_overlap (n w p).1 (n w p).2 (use w p)
  suffices f : S = univ from (mem_filter.mp (show i ∈ S by rw [f];exact mem_univ _)).2
  apply L.covered (u := u) (v := v) h o
  intro z a b x
  by_cases m : A z
  · exact L.incident_flux (n z m).1 (n z m).2 (use z m) _
  apply sum_eq_zero
  intro j mj
  rw [L.sign_zero (fun e => m (spread j z a b e (mem_filter.mp mj).2)),zero_mul]

theorem pair_joined (h : R.Simple) (u v : V) : L.augmented.Joined ({u,v} : Set V)ᶜ := by
  classical
  let D := ({u,v} : Set V)ᶜ
  intro P st x mx y my a
  by_contra b
  have force (Q : V → Prop) (k : L.augmented.StableOn D Q)
      (z w : V) (mz : z ∈ D) (mw : w ∈ D) (p : Q z) (q : ¬ Q w) :
      (L.source ∈ D ∧ Q L.source) ∨ (L.sink ∈ D ∧ Q L.sink) := by
    by_contra! n
    let A (i : V) := i ∈ D ∧ Q i
    have spread (i j) (r : j ≠ u) (e : j ≠ v) (l : L.graph.Inc i j)
        (m : A (L.graph.tail i) ∨ A (L.graph.head i)) : A j := by
      have d : j ∈ D := by simp [D,r,e]
      rcases m with ⟨f,g⟩|⟨f,g⟩
      · rcases l with rfl|rfl
        · exact ⟨d,g⟩
        exact ⟨d,(k _ f _ d (L.edge _)).mp g⟩
      rcases l with rfl|rfl
      · exact ⟨d,(k _ d _ f (L.edge _)).mpr g⟩
      exact ⟨d,g⟩
    have e := L.exclude_side h A (fun t => n.1 t.1 t.2) (fun t => n.2 t.1 t.2)
      ⟨z,mz,p⟩ spread
    have d : w ≠ u ∧ w ≠ v := by simpa [D] using mw
    rcases L.incident w with rfl|rfl|⟨j,l⟩
    · obtain ⟨j,l⟩ := L.outgoing L.distinct
      exact q (spread j _ d.1 d.2 (.inl l) (e j)).2
    · obtain ⟨j,l⟩ := L.incoming L.distinct.symm
      exact q (spread j _ d.1 d.2 (.inr l) (e j)).2
    exact q (spread j _ d.1 d.2 l (e j)).2
  have st' : L.augmented.StableOn D (fun i => ¬ P i) :=
    fun _ c _ d e => not_congr (st _ c _ d e)
  rcases force P st x y mx my a b with ⟨c,p⟩|⟨c,p⟩ <;>
    rcases force _ st' y x my mx b (not_not.mpr a) with ⟨d,q⟩|⟨d,q⟩
  · exact q p
  · exact q ((st _ c _ d ⟨none,rfl⟩).mp p)
  · exact q ((st _ d _ c ⟨none,rfl⟩).mpr p)
  exact q p

end
end Xu.Tiling.Squared.Wiring
