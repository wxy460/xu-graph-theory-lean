import XuGraph.Chapter06.GreedyOrder

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {v : V}

theorem NoTriangle.pull (t : G.NoTriangle) (f : W → V)
    (a : ∀ ⦃x y⦄, H.Adj x y → G.Adj (f x) (f y)) : H.NoTriangle :=
  fun _ _ _ i j k => t _ _ _ (a i) (a j) (a k)

theorem NoTriangle.irrefl (t : G.NoTriangle) (v : V) : ¬G.Adj v v :=
  fun e => t _ _ _ e e e

theorem NoTriangle.loopless (t : G.NoTriangle) : G.Loopless := by
  intro e h
  obtain ⟨⟨x,y⟩,u⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at u
  rw [Loop,← u,Sym2.mk_isDiag_iff] at h
  subst y
  exact t.irrefl _ ⟨e,u.symm⟩

theorem NoTriangle.small_clique [Fintype V] (t : G.NoTriangle) (b : G.Complete) :
    G.order ≤ 2 := by
  by_contra! h
  have p : Fintype.card (Fin 3) ≤ Fintype.card V := by rw [Fintype.card_fin];exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le p
  exact t (f 0) (f 1) (f 2) (b.2 _ _ (f.injective.ne (by decide)))
    (b.2 _ _ (f.injective.ne (by decide))) (b.2 _ _ (f.injective.ne (by decide)))

theorem NoTriangle.high_degree [Fintype V] [Fintype E] [DecidableEq V]
    (t : G.NoTriangle) (a : G.HasChromaticNumber 4) : 4 ≤ G.maxDegree := by
  obtain ⟨H,h⟩ := a.critical (by decide)
  have r : (G.restrict H).NoTriangle :=
    t.pull Subtype.val fun _ _ => G.restrict_adj H _ _
  exact (h.brooks le_rfl (fun b => (show ¬ 4 ≤ 2 by decide)
    (h.value.order_le.trans (r.small_clique b)))).trans (t.loopless.component_degree H)

def farSide (G : UGraph V E) (v : V) := {x | x ≠ v ∧ ¬ G.Adj v x}

theorem NoTriangle.far_odd (t : G.NoTriangle) (a : ¬G.Colorable 3) (v : V) :
    ¬G.Paintable 2 (G.farSide v) := by
  rintro ⟨c,p⟩
  obtain ⟨d,q,_⟩ := p.extend t.loopless (x := v) (fun w => w.1 rfl) 0
    (fun _ i e => (i.2 e).elim)
  apply a (Paintable.extra ⟨d,q⟩ ?_)
  have m (x) (i : x ∈ (insert v (G.farSide v))ᶜ) : G.Adj v x :=
    by_contra fun b => i (.inr ⟨fun r => i (.inl r),b⟩)
  exact fun x i y j => t _ _ _ (m x i) (m y j)

theorem far_size [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple) (v : V) :
    (G.farSide v).ncard + G.degree v + 1 = G.order := by
  have a : (G.farSide v)ᶜ = insert v (↑(G.lastSet v) : Set V) := by
    ext x
    simp [farSide,lastSet_mem,imp_iff_not_or]
  have p : v ∉ (↑(G.lastSet v) : Set V) := by
    rw [Finset.mem_coe,lastSet_mem]
    exact fun e => Loopless.ne (G := G) s.1 e rfl
  have h := ncard_add_ncard_compl (G.farSide v)
  rw [a,ncard_insert_of_notMem p,ncard_coe_finset,G.lastSet_card s,Nat.card_eq_fintype_card,
    ← Nat.add_assoc] at h
  exact h

theorem NoTriangle.small_odd [Fintype V] (t : G.NoTriangle) (m : G.order ≤ 6)
    (h : Chain.HasOddCycle G.step) : ∃ c : Fin 5 → V, ∀ i, G.Adj (c i) (c (i+1)) := by
  obtain ⟨x,p,r,o⟩ := h
  have b := (Chain.CycleLength.bound (R := G.step) (k := p.length) ⟨x,p,r,rfl⟩).2.trans m
  obtain ⟨k,e⟩ := o
  clear r
  cases p with
  | nil => simp [Chain.length,Chain.edges] at e
  | @cons _ y _ a q p =>
    cases p with
    | nil => exact (t.irrefl _ ⟨a,q⟩).elim
    | @cons _ z _ a' q' p =>
      cases p with
      | nil => simp [Chain.length,Chain.edges] at e
      | @cons _ u _ a'' q'' p =>
        cases p with
        | nil => exact (t y x z (G.adj_symm ⟨a,q⟩) ⟨a',q'⟩ (G.adj_symm ⟨a'',q''⟩)).elim
        | @cons _ w _ d i p =>
          cases p with
          | nil => simp [Chain.length,Chain.edges] at e;omega
          | @cons _ r _ l j p =>
            have g : p.length = 0 := by
              change p.length+1+1+1+1+1 ≤ 6 at b
              change p.length+1+1+1+1+1 = _ at e
              omega
            have er : r = x := p.zero_endpoints g
            subst r
            refine ⟨![x,y,z,u,w],?_⟩
            intro f
            fin_cases f
            · exact ⟨a,q⟩
            · exact ⟨a',q'⟩
            · exact ⟨a'',q''⟩
            · exact ⟨d,i⟩
            exact ⟨l,j⟩

theorem NoTriangle.find_five [Finite V] (t : G.NoTriangle) (a : ¬G.Colorable 3)
    (b : (G.farSide v).ncard ≤ 6) :
    ∃ c : Fin 5 → V, (∀ i, c i ∈ G.farSide v) ∧ ∀ i, G.Adj (c i) (c (i+1)) := by
  have n := t.far_odd a v
  have s : (G.farSide v).Nonempty := by
    by_contra! d
    apply n
    rw [d]
    exact ⟨fun _ => 0,by simp [ProperOn]⟩
  rw [paintable_iff s,colorable_two,not_not] at n
  letI := Fintype.ofFinite V
  have j : (G.onVerts s).NoTriangle := t.pull Subtype.val
    fun _ _ => (G.onVerts_adj s _ _).mp
  have u : (G.onVerts s).order ≤ 6 := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at b
    exact b
  obtain ⟨c,h⟩ := j.small_odd u n
  exact ⟨fun i => (c i).val,fun i => (c i).property,fun i => (G.onVerts_adj s _ _).mp (h i)⟩

end Xu.UGraph
