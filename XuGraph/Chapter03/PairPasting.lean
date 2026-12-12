import XuGraph.Chapter03.ContractibleEdge
import XuGraph.Chapter03.PlanarPasting

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E : Type v} {W F : Type*}
  {G : UGraph V E} {H : UGraph W F} {x y : V} {A B S : Set V}

theorem NoWagner.descend (p : G.NoWagner) (m : H.MinorOf G) : H.NoWagner :=
  ⟨fun h => p.1 (MinorOf.trans h m),fun h => p.2 (MinorOf.trans h m)⟩

theorem Robust.pair_link (r : G.Robust univ) (n : x ≠ y)
    (b : A.Nonempty) (i : A ⊆ away x y) (s : G.StableOn (away x y) (· ∈ A)) :
    G.AdjSets {x} A ∧ G.AdjSets {y} A := by
  obtain ⟨v,l⟩ := b
  obtain ⟨u,j,_,z,m,k,a⟩ := (r.2.2 y).exit (x := v) (y := x) ⟨trivial,(i l).2⟩
    ⟨trivial,n⟩ l (fun h => (i h).1 rfl)
  obtain ⟨w,g,_,t,o,f,c⟩ := (r.2.2 x).exit (x := v) (y := y) ⟨trivial,(i l).1⟩
    ⟨trivial,n.symm⟩ l (fun h => (i h).2 rfl)
  have h : z = x := by_contra fun d => k ((s u (i j) z ⟨d,m.2⟩ a).mp j)
  have p : t = y := by_contra fun d => f ((s w (i g) t ⟨o.2,d⟩ c).mp g)
  exact ⟨⟨z,h,u,j,G.adj_symm a⟩,⟨t,p,w,g,G.adj_symm c⟩⟩

noncomputable def pairSide (G : UGraph V E) (S : Set V) (i : x ∈ S) (j : y ∈ S) :=
  ((G.restrict (Subgraph.induced G.Inc S ⟨x,i⟩)).addEdge ⟨x,i⟩ ⟨y,j⟩).simpleCore

theorem pairSide_adj (G : UGraph V E) (i : x ∈ S) (j : y ∈ S) (u v : S) :
    (G.pairSide S i j).Adj u v ↔ (G.Adj u.val v.val ∨
      (u.val = x ∧ v.val = y) ∨ (u.val = y ∧ v.val = x)) ∧ u ≠ v := by
  let J := Subgraph.induced G.Inc S ⟨x,i⟩
  rw [pairSide,simpleCore_adj]
  apply and_congr_left'
  constructor
  · rintro ⟨_|e,h⟩
    · right
      rcases Sym2.eq_iff.mp (show s((⟨x,i⟩ : S),⟨y,j⟩) = s(u,v) from h) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      exact .inr ⟨rfl,rfl⟩
    exact .inl (G.restrict_adj J u v ⟨e,h⟩)
  rintro (a|⟨a,b⟩|⟨a,b⟩)
  · exact keeps_adj (G.full_adj J (fun _ h => h) u v a)
  · exact ⟨none,Sym2.eq_iff.mpr (.inl ⟨Subtype.ext a.symm,Subtype.ext b.symm⟩)⟩
  exact ⟨none,Sym2.eq_iff.mpr (.inr ⟨Subtype.ext b.symm,Subtype.ext a.symm⟩)⟩

theorem pairSide_minor [Finite V] (i : x ∈ S) (j : y ∈ S) (n : x ≠ y)
    (d : Disjoint A S) (a : G.Joined A) (p : G.AdjSets {x} A) (q : G.AdjSets {y} A) :
    (G.pairSide S i j).MinorOf G := by
  classical
  let T : S → Set V := fun u => if u.val = x then {x} ∪ A else {u.val}
  have m (u : S) : u.val ∈ T u := by simp only [T];split <;> simp_all only
      [mem_union,mem_singleton_iff,true_or]
  have l (u : S) {w : V} (h : w ∈ T u) : w = u.val ∨ w ∈ A ∧ u.val = x := by
    simp only [T] at h
    split at h
    · rename_i e
      rcases h with k|k
      · exact .inl ((show w = x from k).trans e.symm)
      exact .inr ⟨k,e⟩
    exact .inl h
  have t (u v : S) (a : u.val = x) (b : v.val = y) : G.AdjSets (T u) (T v) := by
    simp only [T,if_pos a,if_neg (show v.val ≠ x by simpa [b] using n.symm),b]
    exact q.symm.mono subset_union_right Subset.rfl
  apply MinorModel.minor (B := T) _ (simpleCore_simple _)
  refine ⟨fun u => ⟨_,m u⟩,?_,?_,?_⟩
  · intro u
    simp only [T]
    split
    · exact (Joined.singleton G x).of_edge a p
    exact Joined.singleton G _
  · intro u v w h k
    apply Subtype.ext
    rcases l u h with r|⟨r,c⟩ <;> rcases l v k with o|⟨o,f⟩
    · exact r.symm.trans o
    · exact (disjoint_left.mp d o (r.symm ▸ u.property)).elim
    · exact (disjoint_left.mp d r (o.symm ▸ v.property)).elim
    exact c.trans f.symm
  intro u v h
  rcases ((G.pairSide_adj i j u v).mp h).1 with b|⟨c,e⟩|⟨c,e⟩
  · exact ⟨_,m u,_,m v,b⟩
  · exact t u v c e
  exact (t v u e c).symm

def WagnerBelow (n : ℕ) := ∀ {Y I : Type u} (K : UGraph Y I) [Fintype Y] [Fintype I],
  K.order < n → K.Simple → K.NoWagner → K.Planar

theorem WagnerBelow.all [Fintype V] [Finite E] {n : ℕ} (ih : WagnerBelow.{u} n)
    (s : G.order < n) (m : G.NoWagner) : G.Planar := by
  letI := Fintype.ofFinite {p : Sym2 V // p ∈ range G.ends ∧ ¬p.IsDiag}
  have p := ih G.simpleCore s G.simpleCore_simple (m.descend G.simpleCore_minor)
  exact p.of_loopless_adj (Function.Embedding.refl _) (fun a b k h =>
    (G.simpleCore_adj a b).mpr ⟨h,k⟩)

theorem pairSide_planar [Fintype V] (ih : WagnerBelow.{u} G.order) (p : G.NoWagner)
    (r : G.Robust univ) (n : x ≠ y) (i : x ∈ S) (j : y ∈ S)
    (h : A.Nonempty) (s : A ⊆ away x y) (c : G.Joined A) (g : G.StableOn (away x y) (· ∈ A))
    (d : Disjoint A S) : (G.pairSide S i j).Planar := by
  classical
  obtain ⟨l,t⟩ := r.pair_link n h s g
  obtain ⟨v,m⟩ := h
  let K := G.pairSide S i j
  have a : K.order < G.order := Fintype.card_subtype_lt (x := v)
    (p := (· ∈ S)) (disjoint_left.mp d m)
  exact ih K a (simpleCore_simple _) (p.descend (pairSide_minor i j n d c l t))

theorem pair_cut_planar [Fintype V] [Finite E] (ih : WagnerBelow.{u} G.order) (p : G.NoWagner)
    (r : G.Robust univ) (n : x ≠ y) (q : ¬G.Joined (away x y)) : G.Planar := by
  obtain ⟨A,B,a,b,l,k,d,c,j,f,g⟩ := split_islands q
  let S := insert x (insert y A)
  let T := Aᶜ
  have i : x ∈ S := .inl rfl
  have o : y ∈ S := .inr (.inl rfl)
  have u : x ∈ T := fun e => (l e).1 rfl
  have v : y ∈ T := fun e => (l e).2 rfl
  have e : Disjoint B S := by
    apply disjoint_left.mpr
    rintro z m (h|h|h)
    · exact (k m).1 h
    · exact (k m).2 h
    exact disjoint_left.mp d h m
  have ps := pairSide_planar ih p r n i o b k j g e
  have pt := pairSide_planar ih p r n u v a l c f disjoint_compl_right
  have link {D : Set V} (α : x ∈ D) (β : y ∈ D) :
      (G.pairSide D α β).Adj ⟨x,α⟩ ⟨y,β⟩ :=
    (G.pairSide_adj α β _ _).mpr ⟨.inr (.inl ⟨rfl,rfl⟩),fun h => n (congrArg Subtype.val h)⟩
  apply ps.paste_edge pt (.inr (link i o)) (.inr (link u v))
    (Function.Embedding.subtype _) (Function.Embedding.subtype _)
  · intro z
    by_cases w : z ∈ A
    · exact .inl ⟨⟨z,.inr (.inr w)⟩,rfl⟩
    exact .inr ⟨⟨z,w⟩,rfl⟩
  · intro m w h
    change m.val = w.val at h
    rcases m.property with z|z|z
    · exact .inl ⟨Subtype.ext z,Subtype.ext (h.symm.trans z)⟩
    · exact .inr ⟨Subtype.ext z,Subtype.ext (h.symm.trans z)⟩
    exact (w.property (h ▸ z)).elim
  intro m w ne adj
  have inside (z : V) (t : V) (a' : z ∈ A) (a'' : G.Adj z t) : t ∈ S := by
    by_cases b' : t = x
    · exact .inl b'
    by_cases b'' : t = y
    · exact .inr (.inl b'')
    exact .inr (.inr ((f _ (l a') t ⟨b',b''⟩ a'').mp a'))
  have out {D : Set V} (α : x ∈ D) (β : y ∈ D) (l : m ∈ D) (k : w ∈ D) :
      (G.pairSide D α β).Within (Function.Embedding.subtype _) m w :=
    ⟨⟨m,l⟩,⟨w,k⟩,(G.pairSide_adj α β _ _).mpr
      ⟨.inl adj,fun h => ne (congrArg Subtype.val h)⟩,rfl,rfl⟩
  by_cases am : m ∈ A
  · exact .inl (out _ _ (.inr (.inr am)) (inside _ _ am adj))
  by_cases aw : w ∈ A
  · exact .inl (out _ _ (inside _ _ aw (G.adj_symm adj)) (.inr (.inr aw)))
  exact .inr (out _ _ am aw)

end Xu.UGraph
