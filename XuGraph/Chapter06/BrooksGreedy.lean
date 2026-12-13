import XuGraph.Chapter06.BrooksPair

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z : V} {k : ℕ} {c : V → Fin k} {A S : Set V}

theorem ProperOn.extend (h : G.ProperOn S c) (l : G.Loopless) (d : x ∉ S)
    (a : Fin k) (p : ∀ y ∈ S, G.Adj x y → a ≠ c y) :
    ∃ b : V → Fin k, G.ProperOn (insert x S) b ∧ Set.EqOn b c S := by
  refine ⟨fun w => if w = x then a else c w,?_,fun w i => if_neg (show w ≠ x from fun r => d (r ▸ i))⟩
  rintro u (rfl|i) v (rfl|j) e
  · exact (l.ne e rfl).elim
  · simpa only [if_pos rfl,if_neg (l.ne e).symm] using p _ j e
  · simp only [if_neg (l.ne e)]
    exact (p _ i (G.adj_symm e)).symm
  simp only [if_neg (show u ≠ x from fun r => d (r ▸ i)),
    if_neg (show v ≠ x from fun r => d (r ▸ j))]
  exact h _ i _ j e

theorem ProperOn.extend_last (h : G.ProperOn S c) (l : G.Loopless) (d : x ∉ S)
    {L : Finset V} (bound : #(L.image c) < k) (edges : ∀ y ∈ S, G.Adj x y → y ∈ L) :
    ∃ b : V → Fin k, G.ProperOn (insert x S) b ∧ Set.EqOn b c S := by
  obtain ⟨a,_,p⟩ := exists_mem_notMem_of_card_lt_card
    (show #(L.image c) < #(univ : Finset (Fin k)) by simpa)
  exact h.extend l d a fun y i e r => p (mem_image.mpr
    ⟨y,edges y i e,r.symm⟩)

variable [Fintype V]

theorem color_order (l : G.Loopless) (d : ∀ v, #(G.lastSet v) ≤ k)
    (p : G.ProperOn A c) (sub : A ⊆ S) (j : G.Joined Aᶜ) (r : z ∉ S) :
    ∃ b : V → Fin k, G.ProperOn S b ∧ Set.EqOn b c A := by
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf with
  | h S ih =>
    by_cases u : S ⊆ A
    · exact ⟨c,p.mono u,fun _ _ => rfl⟩
    obtain ⟨a,m,n⟩ := Set.not_subset.mp u
    obtain ⟨x,i,o,y,_,t,e⟩ := j.exit (x := a) (y := z) n (fun g => r (sub g)) m r
    have s : A ⊆ S \ {x} := fun v q => ⟨sub q,fun b => o ((show v = x from b) ▸ q)⟩
    obtain ⟨f,g,kf⟩ := ih (S \ {x}) (Set.ncard_lt_ncard
      (show S \ {x} ⊂ S from ⟨Set.diff_subset,fun h => (h i).2 rfl⟩)) s (fun b => r b.1)
    have bound : #(((G.lastSet x).filter (· ∈ S \ {x})).image f) < k := by
      refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le (card_lt_card ?_) (d x))
      exact ⟨filter_subset _ _,fun h => t (mem_filter.mp
        (h (show y ∈ G.lastSet x from mem_filter.mpr ⟨mem_univ _,e⟩))).2.1⟩
    obtain ⟨b,w,u⟩ := g.extend_last l (x := x) (fun h => h.2 rfl) bound
      (fun v a j => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,j⟩,a⟩)
    rw [Set.insert_diff_self_of_mem i] at w
    exact ⟨b,w,fun _ a => (u (s a)).trans (kf a)⟩

theorem BrooksPair.paint (h : G.BrooksPair z x y) (l : G.Loopless)
    (d : ∀ v, #(G.lastSet v) ≤ k) : G.Colorable k := by
  obtain ⟨n,a,b,q,j⟩ := h
  have i : x ∈ G.lastSet z := mem_filter.mpr ⟨mem_univ _,a⟩
  have m : y ∈ G.lastSet z := mem_filter.mpr ⟨mem_univ _,b⟩
  let f : V → Fin k := fun _ => ⟨0,(card_pos.mpr ⟨x,i⟩).trans_le (d z)⟩
  have p : G.ProperOn {x,y} f := by
    rintro _ (rfl|rfl) _ (rfl|rfl) t
    · exact (l.ne t rfl).elim
    · exact (q t).elim
    · exact (q (G.adj_symm t)).elim
    exact (l.ne t rfl).elim
  have sub : ({x,y} : Set V) ⊆ {z}ᶜ := by simp [l.ne a,l.ne b]
  obtain ⟨c,t,u⟩ := color_order (z := z) l d p sub j (fun r => r rfl)
  have lt : #((G.lastSet z).image c) < k := by
    apply lt_of_lt_of_le _ (d z)
    apply lt_of_le_of_ne card_image_le
    intro e
    have j := card_image_iff.mp e
    exact n (j i m ((u (Set.mem_insert _ _)).trans
      (u (Set.mem_insert_of_mem _ (Set.mem_singleton _))).symm))
  obtain ⟨g,r,_⟩ := t.extend_last l (x := z) (fun v => v rfl)
    lt (fun _ _ e => mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show insert z ({z}ᶜ : Set V) = Set.univ by ext;simp;tauto] at r
  exact paintable_univ.mp ⟨g,r⟩

variable [Fintype E] [DecidableEq V]

theorem BrooksPair.color (h : G.BrooksPair z x y) (s : G.Simple) : G.Colorable G.maxDegree :=
  h.paint s.1 fun v => (G.lastSet_card s v).trans_le (le_sup' G.degree (mem_univ v))

theorem Critical.pair (h : G.Critical k) (t : 4 ≤ k) (p : ¬G.Complete) :
    ∃ v x y, G.BrooksPair v x y := by
  let z := G.vertices.some
  apply h.robust.brooks_pair (z := z) h.simple p
  intro x y
  have b : #({x,y} : Finset V) < #(G.lastSet z) := by
    have m : k-1 ≤ G.degree z := h.degree_bound.trans (inf'_le G.degree (mem_univ z))
    rw [G.lastSet_card h.simple z]
    have u := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at u
    omega
  obtain ⟨w,i,j⟩ := exists_mem_notMem_of_card_lt_card b
  simp only [mem_insert,mem_singleton,not_or] at j
  exact ⟨w,(mem_filter.mp i).2,j⟩

theorem Critical.brooks (h : G.Critical k) (t : 4 ≤ k) (p : ¬G.Complete) : k ≤ G.maxDegree := by
  obtain ⟨_,_,_,a⟩ := h.pair t p
  exact h.value.2 (a.color h.simple)

end Xu.UGraph
