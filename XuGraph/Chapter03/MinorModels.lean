import XuGraph.Chapter03.MinorSubdivision

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E : Type v} {W F : Type*} {G : UGraph V E} {H : UGraph W F}
  {S T : Set V} {x y : V} {e : E}

def AdjSets (G : UGraph V E) (S T : Set V) :=
  ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

theorem AdjSets.symm (a : G.AdjSets S T) : G.AdjSets T S :=
  let ⟨x,i,y,j,h⟩ := a
  ⟨y,j,x,i,G.adj_symm h⟩

theorem AdjSets.mono {A B : Set V} (a : G.AdjSets S T) (h : S ⊆ A) (k : T ⊆ B) :
    G.AdjSets A B :=
  let ⟨x,i,y,j,b⟩ := a
  ⟨x,h i,y,k j,b⟩

theorem Joined.singleton (G : UGraph V E) (x : V) : G.Joined {x} := by
  rintro P _ a (rfl : a = x) b (rfl : b = _) h
  exact h

theorem Joined.of_edge (a : G.Joined S) (b : G.Joined T) (d : G.AdjSets S T) :
    G.Joined (S ∪ T) := by
  obtain ⟨u,i,v,j,k⟩ := d
  intro P f x r y s
  have g : G.StableOn S P := fun _ h _ l => f _ (.inl h) _ (.inl l)
  have t : G.StableOn T P := fun _ h _ l => f _ (.inr h) _ (.inr l)
  have q := f _ (.inl i) _ (.inr j) k
  rcases r with r|r <;> rcases s with s|s
  · exact a P g _ r _ s
  · exact fun h => b P t _ j _ s (q.mp (a P g _ r _ i h))
  · exact fun h => a P g _ i _ s (q.mpr (b P t _ r _ j h))
  exact b P t _ r _ s

theorem Joined.of_inter (a : G.Joined S) (b : G.Joined T) (d : (S ∩ T).Nonempty) :
    G.Joined (S ∪ T) := by
  obtain ⟨u,i,j⟩ := d
  intro P f x r y s
  have g : G.StableOn S P := fun _ h _ l => f _ (.inl h) _ (.inl l)
  have t : G.StableOn T P := fun _ h _ l => f _ (.inr h) _ (.inr l)
  exact fun h => s.elim (fun m => a P g _ i _ m) (fun m => b P t _ j _ m)
    (r.elim (fun m => a P g _ m _ i h) (fun m => b P t _ m _ j h))

theorem Joined.exists_adj (h : G.Joined S) (n : ¬S.Subsingleton) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
  by_contra! b
  apply n
  intro x m y i
  apply h (fun t => x = t) _ x m y i rfl
  intro u a v c d
  rw [show u = v from by_contra fun k => b u a v c k d]

theorem Joined.image {φ : V → W} (h : G.Joined S)
    (p : ∀ a b, G.Adj a b → φ a = φ b ∨ H.Adj (φ a) (φ b)) : H.Joined (φ '' S) := by
  rintro P f _ ⟨a,m,rfl⟩ _ ⟨b,n,rfl⟩
  apply h (fun t => P (φ t)) _ _ m _ n
  intro u i v j d
  exact (p u v d).elim (fun l => iff_of_eq (congrArg P l))
    (f _ (mem_image_of_mem _ i) _ (mem_image_of_mem _ j))

theorem identify_adj (n : x ≠ y) (k : G.ends e = s(x,y)) (a b : V) (p : G.Adj a b) :
    identifyEnds n a = identifyEnds n b ∨
      (G.contractEdge e n k).Adj (identifyEnds n a) (identifyEnds n b) := by
  obtain ⟨d,h⟩ := p
  by_cases z : d = e
  · subst d
    left
    rcases Sym2.eq_iff.mp (h.symm.trans k) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [identify_self,identify_other n n]
  exact .inr ((contract_adj n k _ _).mpr ⟨a,b,d,z,h,rfl,rfl⟩)

structure MinorModel (G : UGraph V E) (H : UGraph W F) (B : W → Set V) : Prop where
  nonempty : ∀ i, (B i).Nonempty
  joined : ∀ i, G.Joined (B i)
  unique : ∀ {i j x}, x ∈ B i → x ∈ B j → i = j
  links : ∀ {i j}, H.Adj i j → G.AdjSets (B i) (B j)

namespace MinorModel
variable {B : W → Set V}

theorem contract (m : G.MinorModel H B) (simple : H.Simple) {i : W} (a : x ∈ B i) (b : y ∈ B i)
    (n : x ≠ y) (p : G.ends e = s(x,y)) :
    (G.contractEdge e n p).MinorModel H (fun k => identifyEnds n '' B k) := by
  have eq {u v : V} {j k : W} (s : u ∈ B j) (t : v ∈ B k)
      (r : identifyEnds n u = identifyEnds n v) : j = k := by
    by_cases f : u = y
    · subst u
      rw [m.unique s b]
      rw [identify_self] at r
      by_cases l : v = y
      · exact m.unique b (l ▸ t)
      rw [identify_other _ l] at r
      have d : x = v := congrArg Subtype.val r
      exact m.unique a (d.symm ▸ t)
    rw [identify_other _ f] at r
    by_cases l : v = y
    · subst v
      rw [identify_self] at r
      have d : u = x := congrArg Subtype.val r
      exact (m.unique (d ▸ s) a).trans (m.unique b t)
    rw [identify_other _ l] at r
    have d : u = v := congrArg Subtype.val r
    exact m.unique (d ▸ s) t
  refine ⟨fun k => (m.nonempty k).image _,fun k => (m.joined k).image (identify_adj n p),?_,?_⟩
  · rintro j k _ ⟨u,h,rfl⟩ ⟨v,g,r⟩
    exact eq h g r.symm
  intro j k h
  obtain ⟨u,s,v,t,d⟩ := m.links h
  rcases identify_adj n p u v d with r|r
  · exact (distinct_adj simple h (eq s t r)).elim
  exact ⟨_,mem_image_of_mem _ s,_,mem_image_of_mem _ t,r⟩

theorem of_subsingleton (m : G.MinorModel H B) (s : H.Simple)
    (small : ∀ i, (B i).Subsingleton) : H.MinorOf G := by
  choose f h using m.nonempty
  let φ : W ↪ V := ⟨f,fun i j e => m.unique (e ▸ h i) (h j)⟩
  have d (i j : W) (a : H.Adj i j) : G.Adj (φ i) (φ j) := by
    obtain ⟨x,ix,y,jy,k⟩ := m.links a
    change G.Adj (f i) (f j)
    rwa [small i (h i) ix,small j (h j) jy]
  obtain ⟨j,k⟩ := preserves_of_adj s φ d
  exact .sub k

theorem minor_aux (s : H.Simple) (k : ℕ) :
    ∀ {V : Type u} {E : Type v} {G : UGraph V E} [Fintype V],
      Fintype.card V < k → ∀ B, G.MinorModel H B → H.MinorOf G := by
  classical
  induction k with
  | zero => intro _ _ _ _ h;exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro V E G _ h B m
    by_cases r : ∀ i, (B i).Subsingleton
    · exact m.of_subsingleton s r
    obtain ⟨i,l⟩ := not_forall.mp r
    obtain ⟨x,a,y,b,n,e,p⟩ := (m.joined i).exists_adj l
    have t : Fintype.card {v // v ≠ y} < Fintype.card V :=
      Fintype.card_subtype_lt (x := y) (by simp)
    exact .contract n p (ih (by omega) _ (m.contract s a b n p))

theorem minor [Finite V] (m : G.MinorModel H B) (s : H.Simple) : H.MinorOf G := by
  letI := Fintype.ofFinite V
  exact minor_aux s _ (Nat.lt_succ_self _) B m

theorem of_disjoint (n : ∀ i, (B i).Nonempty) (c : ∀ i, G.Joined (B i))
    (d : Pairwise (fun i j => Disjoint (B i) (B j)))
    (e : ∀ {i j}, H.Adj i j → G.AdjSets (B i) (B j)) : G.MinorModel H B :=
  ⟨n,c,fun {_ _ _} a b => by_contra fun m => disjoint_left.mp (d m) a b,e⟩

theorem biclique_model {L M : Fin 3 → Set V}
    (n : ∀ i, (L i).Nonempty) (n' : ∀ i, (M i).Nonempty)
    (j : ∀ i, G.Joined (L i)) (j' : ∀ i, G.Joined (M i))
    (d : Pairwise (fun i k => Disjoint (L i) (L k)))
    (d' : Pairwise (fun i k => Disjoint (M i) (M k)))
    (b : ∀ i k, Disjoint (L i) (M k)) (a : ∀ i k, G.AdjSets (L i) (M k)) :
    G.MinorModel (biclique (Fin 3)) (Sum.elim L M) := by
  apply of_disjoint (Sum.rec n n') (Sum.rec j j')
  · rintro (i|i) (k|k) h
    · exact d (fun e => h (congrArg Sum.inl e))
    · exact b i k
    · exact (b k i).symm
    exact d' (fun e => h (congrArg Sum.inr e))
  rintro i k ⟨⟨u,v⟩,h⟩
  rcases Sym2.eq_iff.mp (show s(Sum.inl u,Sum.inr v) = s(i,k) from h)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a u v
  exact (a u v).symm

end MinorModel

end Xu.UGraph
