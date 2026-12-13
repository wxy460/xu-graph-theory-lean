import XuGraph.Chapter06.ListSeparator

namespace Xu.UGraph
open Set
open scoped Classical
universe u v

namespace Thomassen
variable {V : Type u} {E : Type v} {G : UGraph V E} {r x y z a b : V}
  {L : V → Finset ℕ} {c d : V → ℕ} {S : Set V} {n : ℕ}

open Fary
variable {P : Finset ℕ} {D : Finset E}

noncomputable def reduced (G : UGraph V E) (r z : V) (P : Finset ℕ) (L : V → Finset ℕ)
    (w : V) := if G.Adj z w ∧ ¬ G.Adj r w then L w \ P else L w

theorem Frame.reserve (h : Frame G r x y L) (rz : G.Adj r z) (xz : G.Adj x z)
    (zy : z ≠ y) (s : G.Simple) :
    ∃ P : Finset ℕ, P.card = 2 ∧ P ⊆ L z ∧ ∀ i ∈ L x, i ∉ P := by
  have t := (h.room z (distinct_adj s rz).symm (distinct_adj s xz).symm zy).1
  obtain ⟨i,_,_,e,_⟩ := h.fixed
  have b : 2 ≤ ((L z).erase i).card := by
    by_cases m : i ∈ L z
    · rw [Finset.card_erase_of_mem m]
      omega
    rw [Finset.erase_eq_of_notMem m]
    omega
  obtain ⟨P,k,r⟩ := Finset.exists_subset_card_eq b
  exact ⟨P,r,k.trans (Finset.erase_subset _ _),fun j u v =>
    (Finset.mem_erase.mp (k v)).1 (Finset.mem_singleton.mp (e ▸ u))⟩

theorem Frame.shrink (h : Frame G r x y L) (s : G.Simple) (e : Ear G r z x b)
    (zy : z ≠ y) (k : Kept G r z D) (p : P.card = 2) :
    Frame (Fary.shrink G (distinct_adj s e.rx) D) ⟨r,distinct_adj s e.rx⟩
      ⟨x,(distinct_adj s e.xa).symm⟩ ⟨y,zy.symm⟩
      (fun w => reduced G r z P L w.val) := by
  have a := distinct_adj s e.rx
  have t (u v : V) (i : u ≠ z) (j : v ≠ z) (d : G.Adj u v) :
      (Fary.shrink G a D).Adj ⟨u,i⟩ ⟨v,j⟩ := by
    simpa only [identify_other a i,identify_other a j] using k.remains a i j d
  refine ⟨t _ _ _ _ h.rx,t _ _ _ _ h.ry,t _ _ _ _ h.xy,?_,?_⟩
  · simpa only [reduced,h.rx,h.ry,not_true_eq_false,and_false,if_false] using h.fixed
  intro w i j f
  have d : w.val ≠ r := fun q => i (Subtype.ext q)
  have m := h.room w.val d (fun q => j (Subtype.ext q)) (fun q => f (Subtype.ext q))
  have g := (k.neighbors s e.rx a w).mpr
  dsimp only [reduced]
  split
  · rename_i q
    have l := Finset.le_card_sdiff P (L w.val)
    have := m.2 q.2
    exact ⟨by omega,fun u => (u (g ⟨d,.inr q.1⟩)).elim⟩
  exact ⟨m.1,fun u => m.2 fun v => u (g ⟨d,.inl v⟩)⟩

theorem restore (s : G.Simple) (e : Ear G r z x b) (k : Kept G r z D) (a : r ≠ z)
    {d : {w // w ≠ z} → ℕ} (p : P.card = 2) (t : P ⊆ L z)
    (u : ∀ i ∈ L x, i ∉ P)
    (q : Fits (shrink G a D) ⟨r,a⟩ (fun w => reduced G r z P L w.val) univ d) :
    ∃ c, Fits G r L univ c := by
  let f := d ∘ identifyEnds a
  have m (w : V) (j : w ≠ z) (i : w ≠ r) : f w ∈ reduced G r z P L w := by
    rw [show f w = d ⟨w,j⟩ by simp [f,identify_other a j]]
    exact q.pick ⟨w,j⟩ trivial (fun h => i (congrArg Subtype.val h))
  have valid (w : V) (j : w ≠ z) (i : w ≠ r) : f w ∈ L w := by
    have d := m w j i
    unfold reduced at d
    split at d
    · exact (Finset.mem_sdiff.mp d).1
    exact d
  obtain ⟨i,g,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({f b} : Finset ℕ).card < P.card by rw [Finset.card_singleton,p];decide)
  have old (w : V) (v : w ≠ r) (d : G.Adj z w) : i ≠ f w := by
    intro j
    have j' : f w ∈ P := j ▸ g
    have a := (distinct_adj s d).symm
    by_cases n : G.Adj r w
    · rcases e.common w n d with rfl|rfl
      · exact u _ (valid w a v) j'
      exact off (Finset.mem_singleton.mpr j)
    have l := m w a v
    simp only [reduced,d,n,not_false_eq_true,and_self,if_true,Finset.mem_sdiff] at l
    exact l.2 j'
  refine ⟨fun w => if w = z then i else f w,?_,?_⟩
  · intro w _ j
    by_cases n : w = z
    · simpa [n] using t g
    simpa [n] using valid w n j
  intro v _ w _ j l b
  by_cases n : v = z
  · subst v
    simpa only [if_pos rfl,if_neg (distinct_adj s b).symm] using old w l b
  by_cases h : w = z
  · subst w
    simpa only [if_pos rfl,if_neg n] using (old v j (G.adj_symm b)).symm
  have diff (v : V) (o : v ≠ z) (r' : v ≠ r) : identifyEnds a v ≠ ⟨r,a⟩ := by
    rw [identify_other a o]
    exact fun t => r' (congrArg Subtype.val t)
  simpa only [if_neg n,if_neg h,f,Function.comp_apply] using
    q.proper _ trivial _ trivial (diff v n j) (diff w h l) (k.remains a n h b)

theorem Frame.step [Fintype V] [Fintype E] (h : Frame G r x y L)
    (m : G.MaximalPlanar) (n : 4 ≤ G.order) (ih : Below.{u,v} G.order) :
    ∃ c, Fits G r L univ c := by
  by_contra bad
  obtain ⟨z,b,zy,e⟩ := h.ear m n ih bad
  obtain ⟨P,p,t,u⟩ := h.reserve e.rx (G.adj_symm e.xa) zy m.1
  obtain ⟨D,k,g⟩ := e.kept m.1
  have a := distinct_adj m.1 e.rx
  have w := k.maximal g m n e.rx a
  have b := shrink_order G a D
  obtain ⟨_,q⟩ := ih (Fary.shrink G a D) (by omega) w.1 w.2.1 (h.shrink m.1 e zy k p)
  exact bad (restore m.1 e k a p t u q)

theorem below (n : ℕ) : Below.{u,v} n := by
  induction n with
  | zero => intro _ _ _ _ _ b;exact (Nat.not_lt_zero _ b).elim
  | succ n ih =>
    intro V E G _ _ b s p r x y L h
    by_cases m : G.order < 4
    · exact h.small s m
    obtain ⟨_,F,H,e,k,t⟩ := (triangulates_iff s p).mpr (by omega)
    letI := Fintype.ofFinite F
    have o : H.order = G.order := rfl
    obtain ⟨f,g⟩ := (h.triangulate t).step k (by omega) (ih.mono (by omega))
    exact ⟨f,g.pull t⟩

end Thomassen

end Xu.UGraph
