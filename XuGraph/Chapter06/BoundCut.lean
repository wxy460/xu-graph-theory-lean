import XuGraph.Chapter06.ColorBoundary

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

namespace ColorBoundary

variable {S T U : Set V} {A B : Set V}

theorem cap_at (a : A.Nonempty) (b : B.Nonempty) (l : A ⊆ Sᶜ) (r : B ⊆ Sᶜ)
    (d : Disjoint A B) (t : G.StableOn Sᶜ (· ∈ A))
    (h : ∀ v ∈ S, G.Joined (S \ {v})ᶜ) (v) (j : v ∈ S) : G.AdjSets A {v} := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,q⟩ := b
  have m : x ∈ (S \ {v})ᶜ := fun i => l p i.1
  have n : y ∈ (S \ {v})ᶜ := fun i => r q i.1
  obtain ⟨u,g,_,w,f,e,k⟩ := (h v j).exit m n p (disjoint_left.mp d.symm q)
  exact ⟨u,g,w,by_contra fun z => e ((t u (l g) w (fun o => f ⟨o,z⟩) k).mp g),k⟩

theorem border (m : ¬G.Joined Sᶜ) (h : ∀ v ∈ S, G.Joined (S \ {v})ᶜ) :
    ∃ T U, Nonempty (G.ColorBoundary S T U) := by
  obtain ⟨A,B,a,b,l,r,d,p,q,t,u⟩ := split_islands m
  have s : S ⊆ Aᶜ := fun _ i j => l j i
  have w : Disjoint B (S ∪ A) :=
    disjoint_left.mpr fun _ i j => j.elim (r i) (disjoint_left.mp d.symm i)
  refine ⟨S ∪ A,Aᶜ,⟨⟨⟨subset_union_left,⟨B,b,q⟩,w,cap_at b a r l d.symm u h⟩,
    ⟨s,⟨A,a,p⟩,disjoint_compl_right,cap_at a b l r d t h⟩,fun _ i j => i.resolve_right j,?_⟩⟩⟩
  intro x y e
  by_cases i : x ∈ A
  · refine .inl ⟨.inr i,?_⟩
    by_cases j : y ∈ S
    · exact .inl j
    exact .inr ((t x (l i) y j e).mp i)
  by_cases j : y ∈ A
  · by_cases o : x ∈ S
    · exact .inl ⟨.inl o,.inr j⟩
    exact (i ((t x o y (l j) e).mpr j)).elim
  exact .inr ⟨i,j⟩

theorem stays (q : G.ColorBoundary S T U) : G.StableOn Sᶜ (· ∈ T) := by
  intro x a y b e
  rcases q.edges _ _ e with ⟨i,j⟩|⟨i,j⟩
  · exact iff_of_true i j
  exact iff_of_false (fun k => a (q.overlap _ k i)) (fun k => b (q.overlap _ k j))

theorem stable_list {P : V → Prop} (s : G.StableOn S P) {l : List V} (p : l.IsChain G.Adj)
    (i : ∀ v ∈ l, v ∈ S) : ∀ u ∈ l, ∀ v ∈ l, P u ↔ P v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      obtain ⟨t,h⟩ := List.isChain_cons_cons.mp p
      have r := ih h (fun _ k => i _ (List.mem_cons_of_mem _ k))
      have g (u) (v : u ∈ a :: b :: l) : P b ↔ P u := by
        rcases List.mem_cons.mp v with rfl|w
        · exact (s _ (i _ List.mem_cons_self) _ (i _ (by simp)) t).symm
        exact r _ List.mem_cons_self _ w
      exact fun _ x _ y => (g _ x).symm.trans (g _ y)

theorem second_neighbor [Fintype V] [Fintype E] (q : G.ColorBoundary S T U)
    (m : G.MaximalPlanar) (n : 4 ≤ G.order) (i : x ∈ S) (z : V) :
    ∃ v ∈ S, v ≠ z ∧ G.Adj x v := by
  obtain ⟨a,p,j,g,h⟩ := q.left.meet x i
  obtain ⟨b,t,l,f,k⟩ := q.right.meet x i
  have : j = x := g
  subst j
  have : l = x := f
  subst l
  have u : a ∉ T := disjoint_left.mp q.left.off p
  have v : b ∉ U := disjoint_left.mp q.right.off t
  have w := (q.edges b x k).resolve_right (fun g => v g.1)
  by_contra! e
  have step (l : List V) (r : l.IsChain G.Adj) (a₁ : a ∈ l) (b₁ : b ∈ l)
      (s : ∀ y ∈ l, y ∈ Sᶜ) : False := u ((stable_list q.stays r s a a₁ b b₁).mpr w.1)
  obtain ⟨l,r⟩ := Fary.get_belt m n x
  by_cases j : z ∈ S ∧ z ∈ l
  · obtain ⟨o,d,f⟩ := List.append_of_mem j.2
    subst l
    have g := r.turn
    have za : a ≠ z := fun f => u (q.left.sub (f.symm ▸ j.1))
    have zb : b ≠ z := fun f => v (q.right.sub (f.symm ▸ j.1))
    apply step (d ++ o) (List.isChain_cons.mp g.chain).2
    · exact (List.mem_cons.mp ((g.mem a).mpr (G.adj_symm h))).resolve_left za
    · exact (List.mem_cons.mp ((g.mem b).mpr (G.adj_symm k))).resolve_left zb
    intro y t s
    exact e _ s (fun b => (List.nodup_cons.mp g.nd).1 (b ▸ t))
      ((g.mem y).mp (List.mem_cons_of_mem _ t))
  exact step l r.chain ((r.mem _).mpr (G.adj_symm h)) ((r.mem _).mpr (G.adj_symm k))
    (fun y t s => e _ s (fun b => j (b ▸ show y ∈ S ∧ y ∈ l from ⟨s,t⟩)) ((r.mem y).mp t))

end ColorBoundary

end

end Xu.UGraph
