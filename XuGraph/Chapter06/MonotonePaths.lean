import XuGraph.Chapter06.ColorOrientation
import XuGraph.Chapter01.TransitiveTournament

namespace Xu.DGraph
variable {V E α : Type*} {D : DGraph V E} {m n k : ℕ}

theorem product_coloring (R S : V → V → Prop) (h : ∀ a b, D.Arc a b → R a b ∨ S a b)
    (r : (D.select R).underlying.Colorable m)
    (s : (D.select S).underlying.Colorable n) :
    D.underlying.Colorable (m*n) := by
  obtain ⟨f,p⟩ := r
  obtain ⟨g,q⟩ := s
  let c i := finProdFinEquiv (f i,g i)
  have sep (a b) (e : D.Arc a b) : c a ≠ c b := by
    intro t
    obtain ⟨u,v⟩ := Prod.mk.inj (finProdFinEquiv.injective t)
    rcases h a b e with i|j
    · exact p a b (((D.select R).underlying_adj _ _).mpr
        (.inl ((D.select_arc R _ _).mpr ⟨e,i⟩))) u
    exact q a b (((D.select S).underlying_adj _ _).mpr
      (.inl ((D.select_arc S _ _).mpr ⟨e,j⟩))) v
  refine ⟨c,fun a b e => ?_⟩
  rcases (D.underlying_adj _ _).mp e with d|d
  · exact sep _ _ d
  exact (sep _ _ d).symm

def orderedPath (D : DGraph V E) (f : V → α) (R : α → α → Prop) (k : ℕ) :=
  ∃ x y, ∃ p : D.DirectedWalk x y, p.Simple ∧ p.Path ∧ p.length = k ∧
    p.vertices.Pairwise (fun a b => R (f a) (f b))

theorem ordered_of_not_colorable [Finite V] (l : D.underlying.Loopless)
    (f : V → α) (R : α → α → Prop) [Trans R R R]
    (h : ¬ (D.select fun a b => R (f a) (f b)).underlying.Colorable k) :
    D.orderedPath f R k := by
  let T a b := R (f a) (f b)
  let H := D.select T
  obtain ⟨x,y,p,u,_,d⟩ := (path_or_colors (select_loopless l T) k).resolve_left h
  have step (a b) (e : H.Arc a b) := ((D.select_arc T _ _).mp e).2
  have c := (labels_chain R f step p).pairwise
  obtain ⟨q,t,v⟩ := p.map_vertices (T := D.step) id fun e _ _ i => ⟨e.val,i⟩
  rw [List.map_id] at t
  have s : q.Simple := by rw [Chain.Simple,t]; exact u
  have w : q.vertices.Pairwise (fun a b => R (f a) (f b)) := by
    rw [t]
    exact List.pairwise_map.mp c
  exact ⟨x,y,q,s,q.simple_path D.compatible s,v.trans d,w⟩

theorem chvatal_komlos [Finite V] [LinearOrder α] (l : D.underlying.Loopless)
    (f : V → α) (h : m*n < D.underlying.chi) :
    D.orderedPath f (· ≤ ·) m ∨ D.orderedPath f (· > ·) n := by
  by_cases r : (D.select fun a b => f a ≤ f b).underlying.Colorable m
  · refine .inr (ordered_of_not_colorable l f (· > ·) ?_)
    intro s
    exact h.not_ge (l.chi_le.mpr (product_coloring _ _ (fun a b _ => le_or_gt _ _) r s))
  exact .inl (ordered_of_not_colorable l f (· ≤ ·) r)

variable {N : ℕ}

theorem ordered_in_upper [NeZero N] {f : Fin N → α} {R : α → α → Prop}
    (t : (upper N).orderedPath f R k) :
    ∃ g : Fin (k+1) → Fin N, StrictMono g ∧
      ∀ ⦃i j⦄, i < j → R (f (g i)) (f (g j)) := by
  obtain ⟨x,y,p,_,_,d,e⟩ := t
  have a := (labels_chain (· < ·) id (fun i j => (upper_arc N i j).mp) p).pairwise
  rw [List.map_id] at a
  have u := p.length_vertices.trans (congrArg Nat.succ d)
  exact ⟨fun i => p.vertices.get (i.cast u.symm),
    fun _ _ h => a.rel_get_of_lt h,fun _ _ h => e.rel_get_of_lt h⟩

theorem monotone_subsequence [LinearOrder α] {f : Fin N → α} (d : Function.Injective f)
    (h : m*n < N) :
    (∃ g : Fin (m+1) → Fin N, StrictMono g ∧ StrictMono (f ∘ g)) ∨
    ∃ g : Fin (n+1) → Fin N, StrictMono g ∧ StrictAnti (f ∘ g) := by
  haveI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h)⟩
  have c := upper_tournament N
  have e : (upper N).underlying.chi = N :=
    ((UGraph.chi_order c.1).mpr c).unique.trans (Fintype.card_fin N)
  rcases chvatal_komlos c.1.1 f (h.trans_eq e.symm) with u|u
  · obtain ⟨g,t,b⟩ := ordered_in_upper u
    exact .inl ⟨g,t,fun _ _ q => lt_of_le_of_ne (b q) (d.ne (t q).ne)⟩
  obtain ⟨g,t,b⟩ := ordered_in_upper u
  exact .inr ⟨g,t,b⟩

theorem erdos_szekeres {f : Fin (m*n+1) → ℤ} (d : Function.Injective f) :
    (∃ g : Fin m → Fin (m*n+1), StrictMono g ∧ StrictMono (f ∘ g)) ∨
    ∃ g : Fin n → Fin (m*n+1), StrictMono g ∧ StrictAnti (f ∘ g) := by
  rcases monotone_subsequence d (Nat.lt_succ_self (m*n)) with ⟨g,t,b⟩|⟨g,t,b⟩
  · exact .inl ⟨g ∘ Fin.castSucc,t.comp (fun _ _ l => l),b.comp (fun _ _ l => l)⟩
  exact .inr ⟨g ∘ Fin.castSucc,t.comp (fun _ _ l => l),b.comp_strictMono (fun _ _ l => l)⟩

end Xu.DGraph
