import XuGraph.Chapter03.FanInterval
import XuGraph.Chapter03.MaximalOuter

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {x y : V} {S : Set V}

theorem Robust.pull_back [Finite W] (h : G.Robust S) (φ : W ↪ V)
    (m : ∀ w, φ w ∈ S) (o : ∀ v ∈ S, ∃ w, φ w = v)
    (l : ∀ u v, G.Adj (φ u) (φ v) → H.Adj u v) : H.Robust univ := by
  have c : H.Connected := G.reach_of_joined φ _ m o φ.injective l h.2.1
  apply Block.robust
  refine ⟨c,fun a => ((H.after_all c a)).mpr ?_⟩
  apply G.reach_of_joined (fun u : {v // v ≠ a} => φ u.val)
    (fun u v => H.Adj u.val v.val) _ _ _ _ (h.2.2 (φ a))
  · exact fun u => ⟨m u,fun e => u.property (φ.injective e)⟩
  · intro v i
    obtain ⟨w,rfl⟩ := o _ i.1
    exact ⟨⟨w,fun e => i.2 (congrArg φ e)⟩,rfl⟩
  · exact fun _ _ eq => Subtype.ext (φ.injective eq)
  exact fun _ _ => l _ _

variable [Finite V]

theorem NoWagner.few (n : G.NoWagner) (d : x ≠ y) (e : G.Adj x y)
    (r : G.Robust (away x y)) (φ : W ↪ V) (h : ∀ i, φ i ∈ away x y)
    (X Y : W → Prop) (l : ∀ i, X i → G.Adj x (φ i)) (g : ∀ i, Y i → G.Adj y (φ i)) :
    FewShared X Y := by
  intro a b c ab ac bc ax bx cx ay by' cy
  refine n.separate_neighbors (T := away x y) (fun i => i.1 rfl) (fun i => i.2 rfl) d e
    (h a) (h b) (h c) (φ.injective.ne ab) (φ.injective.ne ac) (φ.injective.ne bc)
    ?_ ⟨r.2.2 _,r.2.2 _,r.2.2 _⟩
  rintro z (i|i|i)
  · exact i.symm ▸ And.intro (l _ ax) (g _ ay)
  · exact i.symm ▸ And.intro (l _ bx) (g _ by')
  exact (show z = φ c from i).symm ▸ And.intro (l _ cx) (g _ cy)

theorem NoWagner.fits (n : G.NoWagner) (d : x ≠ y) (e : G.Adj x y)
    (φ : W ↪ V) (h : ∀ i, φ i ∈ away x y)
    (X Y : W → Prop) (l : ∀ i, X i → G.Adj x (φ i)) (g : ∀ i, Y i → G.Adj y (φ i))
    (j : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) : H.FitsBetween X Y := by
  intro a b u v m A B s t k
  have xout (D : Set W) : x ∉ φ '' D := by rintro ⟨w,_,r⟩;exact (h w).1 r
  have yout (D : Set W) : y ∉ φ '' D := by rintro ⟨w,_,r⟩;exact (h w).2 r
  have z := n.cross d e (h a).1 (h a).2 (h b).1 (h b).2 (φ.injective.ne m)
    (g _ u) (g _ v) (s.image φ j) (t.image φ j) (disjoint_image_of_injective φ.injective k)
    (xout _) (yout _) (xout _) (yout _)
  exact z.imp (fun o w i q => o ⟨_,rfl,_,mem_image_of_mem _ i,l _ q⟩)
    (fun o w i q => o ⟨_,rfl,_,mem_image_of_mem _ i,l _ q⟩)

noncomputable def returnVertex (y : V) : V ↪ Option {v // v ≠ y} where
  toFun v := if h : v = y then none else some ⟨v,h⟩
  inj' := by
    intro u v h
    dsimp only at h
    split at h <;> split at h
    · exact (by assumption : u = y).trans (by assumption : v = y).symm
    · contradiction
    · contradiction
    exact congrArg Subtype.val (Option.some.inj h)

theorem Planar.reinsert [Finite E] (b : ∃ v, v ≠ y) {R : (G.dropVertex y b).PlaneGraph}
    (D : R.Face) (s : ∀ v : {w // w ≠ y}, G.Adj y v.val → R.touches D v) : G.Planar := by
  have some_eq {u : V} {a : {w // w ≠ y}} (m : returnVertex y u = some a) : u = a.val := by
    by_cases h : u = y
    · simp [returnVertex,h] at m
    exact congrArg Subtype.val (Option.some.inj ((dif_neg h).symm.trans m))
  apply Planar.in_face D (returnVertex y)
  · intro u v _ d a c l r
    rw [some_eq l,some_eq r] at d
    exact (G.drop_adj y b _ _).mpr d
  intro u v d m a l
  have r : u = y := (returnVertex y).injective (m.trans (show returnVertex y y = none from by simp [returnVertex]).symm)
  rw [r,some_eq l] at d
  exact s a d

theorem Representation.neighbors_pulled {K : UGraph V F} {j : F ↪ E} [Finite E]
    (R : G.PlaneGraph) (b : ∃ v, v ≠ x)
    (i : K.Preserves G (Function.Embedding.refl _) j) :
    ∃ D : ((R.pull i).restrict (K.offVertex x b)).Face, (R.pull i).point x ∈ D.points ∧
      ∀ v : {w // w ≠ x}, G.Adj x v.val → ((R.pull i).restrict (K.offVertex x b)).touches D v := by
  let J := G.offVertex x b
  let T := K.offVertex x b
  obtain ⟨U,h,m⟩ := R.neighbors_on_face J (x := x) fun e => e rfl
  have sub : ((R.pull i).restrict T).carrier ⊆ (R.restrict J).carrier := by
    rintro z (⟨v,rfl⟩|g)
    · exact (R.restrict J).vertex_mem v
    obtain ⟨d,t,rfl⟩ := mem_iUnion.mp g
    have q : K.ends d.val = G.ends (j d.val) := by
      rw [← i,← K.at_pair];rfl
    have a : j d.val ∈ J.edges := by
      intro v l
      rw [Inc,← q] at l
      exact T.closed d.property l
    exact (R.restrict J).edge_mem ⟨j d.val,a⟩ t
  exact ⟨U.parent sub,U.subset_parent sub h,fun v a => closure_mono (U.subset_parent sub) (m v a)⟩

end Xu.UGraph
