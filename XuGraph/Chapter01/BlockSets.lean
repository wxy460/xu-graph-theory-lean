import XuGraph.Chapter01.Blocks

namespace Xu.UGraph
variable {V E W : Type*} (G : UGraph V E) {S : Set V}

def StableOn (S : Set V) (P : V → Prop) :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (P x ↔ P y)

def Joined (S : Set V) :=
  ∀ P : V → Prop, G.StableOn S P → ∀ x ∈ S, ∀ y ∈ S, P x → P y

def Robust (S : Set V) :=
  S.Nonempty ∧ G.Joined S ∧ ∀ x, G.Joined (S \ {x})

def MaximalIn (S A : Set V) :=
  A ⊆ S ∧ G.Robust A ∧ ∀ B, B ⊆ S → G.Robust B → A ⊆ B → B ⊆ A

def Full (H : Subgraph G.Inc) :=
  ∀ e, (∀ v, G.Inc e v → v ∈ H.verts) → e ∈ H.edges

theorem joined_of_reach (f : W → V) (r : W → W → Prop)
    (mem : ∀ w, f w ∈ S) (onto : ∀ x ∈ S, ∃ w, f w = x)
    (step : ∀ a b, r a b → G.Adj (f a) (f b))
    (reach : ∀ a b, Relation.ReflTransGen r a b) : G.Joined S := by
  intro P stable x hx y hy px
  obtain ⟨a,rfl⟩ := onto x hx
  obtain ⟨b,rfl⟩ := onto y hy
  clear hx hy
  induction reach a b with
  | refl => exact px
  | @tail u v _ adj ih => exact (stable _ (mem u) _ (mem v) (step _ _ adj)).mp ih

theorem reach_of_joined (f : W → V) (r : W → W → Prop)
    (mem : ∀ w, f w ∈ S) (onto : ∀ x ∈ S, ∃ w, f w = x)
    (inj : Function.Injective f) (step : ∀ a b, G.Adj (f a) (f b) → r a b)
    (joined : G.Joined S) : ∀ a b, Relation.ReflTransGen r a b := by
  intro a b
  let P (x : V) := ∃ u, f u = x ∧ Relation.ReflTransGen r a u
  have stable : G.StableOn S P := by
    intro x hx y hy adj
    obtain ⟨u,rfl⟩ := onto x hx
    obtain ⟨v,rfl⟩ := onto y hy
    constructor
    · rintro ⟨t,eq,path⟩
      obtain rfl := inj eq
      exact ⟨v,rfl,path.tail (step _ _ adj)⟩
    · rintro ⟨t,eq,path⟩
      obtain rfl := inj eq
      exact ⟨u,rfl,path.tail (step _ _ (G.adj_symm adj))⟩
  obtain ⟨u,eq,path⟩ := joined P stable _ (mem a) _ (mem b) ⟨a,rfl,.refl⟩
  exact inj eq ▸ path

theorem restrict_adj (H : Subgraph G.Inc) (x y : H.verts) :
    (G.restrict H).Adj x y → G.Adj x.val y.val := by
  rintro ⟨a,r⟩
  refine ⟨a.val,?_⟩
  rw [← G.restrict_ends H a,r]
  rfl

theorem full_adj (H : Subgraph G.Inc) (full : G.Full H) (x y : H.verts) :
    G.Adj x.val y.val → (G.restrict H).Adj x y := by
  rintro ⟨a,r⟩
  have ha : a ∈ H.edges := by
    apply full
    intro v hv
    rw [Inc,r,Sym2.mem_iff] at hv
    rcases hv with rfl|rfl
    · exact x.property
    · exact y.property
  let b : H.edges := ⟨a,ha⟩
  refine ⟨b,?_⟩
  obtain ⟨⟨u,v⟩,eq⟩ := Sym2.mk_surjective ((G.restrict H).ends b)
  change s(u,v) = (G.restrict H).ends b at eq
  have pair : s(u.val,v.val) = s(x.val,y.val) :=
    (congrArg (Sym2.map Subtype.val) eq).trans ((G.restrict_ends H b).trans r)
  rw [← eq,Sym2.eq_iff]
  rcases Sym2.eq_iff.mp pair with ⟨l,t⟩|⟨l,t⟩
  · exact .inl ⟨Subtype.ext l,Subtype.ext t⟩
  · exact .inr ⟨Subtype.ext l,Subtype.ext t⟩

theorem after_all [Finite V] (h : G.Connected) (x : V) :
    G.ConnectedVertex x ↔ ∀ u v, (G.withoutVertex x).r u v := by
  by_cases ne : ∃ y, y ≠ x
  · exact G.connected_after_iff h x ne
  haveI : IsEmpty {y : V // y ≠ x} := ⟨fun y => ne ⟨y.val,y.property⟩⟩
  constructor
  · exact fun _ u => isEmptyElim u
  · intro _
    haveI : IsEmpty (Quotient (G.withoutVertex x)) :=
      ⟨fun a => Quotient.inductionOn a (fun u => isEmptyElim u)⟩
    simp [ConnectedVertex,CutVertex,componentsAfter]

theorem robust_of_block [Finite V] (H : Subgraph G.Inc) (h : (G.restrict H).Block) :
    G.Robust H.verts := by
  have hc : G.Joined H.verts := G.joined_of_reach (fun u : H.verts => u.val) (G.restrict H).Adj
    Subtype.property (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (G.restrict_adj H) h.1
  refine ⟨H.nonempty,hc,fun x => ?_⟩
  by_cases hx : x ∈ H.verts
  · let a : H.verts := ⟨x,hx⟩
    have reach := ((G.restrict H).after_all h.1 a).mp (h.2 a)
    apply G.joined_of_reach (fun u : {v : H.verts // v ≠ a} => u.val.val)
      (fun u v => (G.restrict H).Adj u.val v.val) _ _ _ reach
    · exact fun u => ⟨u.val.property,fun eq => u.property (Subtype.ext eq)⟩
    · exact fun y hy => ⟨⟨⟨y,hy.1⟩,fun eq => hy.2 (congrArg Subtype.val eq)⟩,rfl⟩
    · exact fun _ _ => G.restrict_adj H _ _
  · have same : H.verts \ {x} = H.verts := by ext y;by_cases e : y = x <;> simp [e,hx]
    rwa [same]

theorem block_of_robust [Finite V] (H : Subgraph G.Inc) (full : G.Full H) (h : G.Robust H.verts) :
    (G.restrict H).Block := by
  have hc : (G.restrict H).Connected := G.reach_of_joined (fun u : H.verts => u.val)
    (G.restrict H).Adj Subtype.property (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    Subtype.val_injective (G.full_adj H full) h.2.1
  refine ⟨hc,fun a => ((G.restrict H).after_all hc a).mpr ?_⟩
  apply G.reach_of_joined (fun u : {v : H.verts // v ≠ a} => u.val.val)
    (fun u v => (G.restrict H).Adj u.val v.val) _ _ _ _ (h.2.2 a.val)
  · exact fun u => ⟨u.val.property,fun eq => u.property (Subtype.ext eq)⟩
  · exact fun y hy => ⟨⟨⟨y,hy.1⟩,fun eq => hy.2 (congrArg Subtype.val eq)⟩,rfl⟩
  · exact fun _ _ eq => Subtype.ext (Subtype.ext eq)
  · exact fun _ _ => G.full_adj H full _ _

theorem isBlock_iff [Finite V] (B : Subgraph G.Inc) :
    G.IsBlock B ↔ G.Full B ∧ G.MaximalIn Set.univ B.verts := by
  constructor
  · intro h
    have robust := G.robust_of_block B h.1
    have extend (A : Set V) (ra : G.Robust A) (sub : B.verts ⊆ A) :
        A ⊆ B.verts ∧ (Subgraph.induced G.Inc A ra.1).edges ⊆ B.edges := by
      let H := Subgraph.induced G.Inc A ra.1
      have full : G.Full H := fun _ f => f
      exact h.2 H (G.block_of_robust H full ra) sub (fun _ he _ inc => sub (B.closed he inc))
    refine ⟨fun _ he => (extend B.verts robust Set.Subset.rfl).2 he,Set.subset_univ _,
      robust,fun A _ ra sub => (extend A ra sub).1⟩
  · rintro ⟨full,_,robust,maximal⟩
    refine ⟨G.block_of_robust B full robust,fun H hH sub _ => ?_⟩
    have s := maximal H.verts (Set.subset_univ _) (G.robust_of_block H hH) sub
    exact ⟨s,fun e he => full e (fun _ inc => s (H.closed he inc))⟩

theorem block_vertex_bijection [Finite V] :
    Function.Bijective (fun B : {H : Subgraph G.Inc // G.IsBlock H} =>
      (⟨B.val.verts,((G.isBlock_iff _).mp B.property).2⟩ :
        {A : Set V // G.MaximalIn Set.univ A})) := by
  constructor
  · rintro ⟨⟨s,t,hs,he⟩,a⟩ ⟨⟨u,v,hu,hv⟩,b⟩ eq
    have same : s = u := congrArg Subtype.val eq
    subst u
    have ta := ((G.isBlock_iff _).mp a).1
    have tb := ((G.isBlock_iff _).mp b).1
    have sameE : t = v := Set.Subset.antisymm
      (fun e et => tb e (fun _ inc => he et inc)) (fun e ev => ta e (fun _ inc => hv ev inc))
    subst v
    rfl
  · rintro ⟨A,h⟩
    exact ⟨⟨Subgraph.induced G.Inc A h.2.1.1,(G.isBlock_iff _).mpr ⟨fun _ f => f,h⟩⟩,rfl⟩

end Xu.UGraph
