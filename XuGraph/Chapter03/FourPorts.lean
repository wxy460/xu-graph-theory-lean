import XuGraph.Chapter03.Wagner
import XuGraph.Chapter03.Uncontract

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

def FourPorts (G : UGraph V E) := ∀ x, ∀ f : Fin 4 ↪ E, (∀ i, G.Inc (f i) x) →
  ∃ A : Fin 4 → Set V, (∀ i, x ∉ A i) ∧ (∀ i, G.Joined (A i)) ∧
    (∀ i, ∃ y ∈ A i, G.ends (f i) = s(x,y)) ∧
    Pairwise (fun i j => Disjoint (A i) (A j) ∧ G.AdjSets (A i) (A j))

theorem Complete.four_ports (s : G.Complete) : G.FourPorts := by
  intro x f t
  choose y m using fun i => (t i).other_end
  have inj : Function.Injective y := by
    intro i j e
    apply f.injective
    apply s.1.2
    rw [m,m,e]
  refine ⟨fun i => {y i},fun i => distinct_adj s.1 ⟨_,m i⟩,fun i => Joined.singleton G (y i),
    fun i => ⟨_,rfl,m i⟩,fun i j n => ?_⟩
  exact Cluster.linked_one (inj.ne n) (s.2 _ _ (inj.ne n))

theorem FourPorts.iso (p : G.FourPorts) (d : G.Iso H) : H.FourPorts := by
  have g : G.Preserves H d.vertex.toEmbedding d.edge.toEmbedding :=
    fun e => (d.map_ends e).symm
  intro u f h
  obtain ⟨x,rfl⟩ := d.vertex.surjective u
  let k := f.trans d.edge.symm.toEmbedding
  have r (i : Fin 4) : d.edge (k i) = f i := d.edge.apply_symm_apply _
  have b (i : Fin 4) : G.Inc (k i) x := by
    apply g.inc.mpr
    change H.Inc (d.edge (k i)) _
    rw [r]
    exact h i
  obtain ⟨A,n,c,a,l⟩ := p x k b
  refine ⟨fun i => d.vertex '' A i,?_,fun i => (c i).image (fun _ _ z => .inr (g.adj z)),?_,?_⟩
  · rintro i ⟨y,j,t⟩
    exact n i (d.vertex.injective t ▸ j)
  · intro i
    obtain ⟨y,t,w⟩ := a i
    refine ⟨_,mem_image_of_mem d.vertex t,?_⟩
    rw [← r,d.map_ends,w,Sym2.map_mk]
  intro i j z
  obtain ⟨m,u,b,v,t,e⟩ := l z
  exact ⟨disjoint_image_of_injective d.vertex.injective m,_,mem_image_of_mem _ b,
    _,mem_image_of_mem _ t,g.adj e⟩

def collapseFrom (G : UGraph V E) (S : Set E) (x : V) : V ⊕ ↥S → V :=
  Sum.elim id (fun e => if G.startAt e.val = x then G.finishAt e.val else G.startAt e.val)

variable (G) (S : Set E) (x : V)
theorem collapse_step (u : V ⊕ ↥S) : u = .inl (G.collapseFrom S x u) ∨
    (G.subdivide S).Adj u (.inl (G.collapseFrom S x u)) := by
  rcases u with v|d
  · exact .inl rfl
  right
  dsimp [collapseFrom]
  split
  · exact ⟨.inr (d,true),rfl⟩
  exact ⟨.inr (d,false),Sym2.eq_swap⟩

theorem collapse_fiber (v : V) : (G.subdivide S).Joined (G.collapseFrom S x ⁻¹' {v}) := by
  intro P t u h w i
  have k (a : V ⊕ ↥S) (b : a ∈ G.collapseFrom S x ⁻¹' {v}) : P a ↔ P (.inl v) := by
    change G.collapseFrom S x a = v at b
    have l := G.collapse_step S x a
    rw [b] at l
    exact l.elim (fun q => iff_of_eq (congrArg P q)) (t a b _ rfl)
  exact ((k u h).trans (k w i).symm).mp

theorem collapse_adj (a b : V) (h : G.Adj a b) :
    ∃ u v, (G.subdivide S).Adj u v ∧ G.collapseFrom S x u = a ∧ G.collapseFrom S x v = b := by
  obtain ⟨e,p⟩ := h
  have z : ∃ u v, (G.subdivide S).Adj u v ∧ G.collapseFrom S x u = G.startAt e ∧
      G.collapseFrom S x v = G.finishAt e := by
    by_cases t : e ∈ S
    · let j : ↥S := ⟨e,t⟩
      by_cases d : G.startAt e = x
      · exact ⟨.inl _,.inr j,⟨.inr (j,false),rfl⟩,rfl,if_pos d⟩
      exact ⟨.inr j,.inl _,⟨.inr (j,true),rfl⟩,if_neg d,rfl⟩
    exact ⟨.inl _,.inl _,⟨.inl ⟨e,t⟩,rfl⟩,rfl,rfl⟩
  obtain ⟨u,v,m,i,j⟩ := z
  rcases Sym2.eq_iff.mp ((G.at_pair e).trans p) with ⟨d,f⟩|⟨d,f⟩
  · exact ⟨u,v,m,i.trans d,j.trans f⟩
  exact ⟨v,u,(G.subdivide S).adj_symm m,j.trans f,i.trans d⟩

theorem collapse_port (s : G.Simple) (i : Pieces S) {v : V}
    (e : G.ends (Pieces.original i) = s(x,v)) (k : (G.subdivide S).Inc i (.inl x)) :
    ∃ w, G.collapseFrom S x w = v ∧ (G.subdivide S).ends i = s(.inl x,w) := by
  have n : x ≠ v := distinct_adj s ⟨_,e⟩
  rcases i with d|⟨d,_|_⟩
  · exact ⟨.inl v,rfl,congrArg (Sym2.map (Sum.inl : V → V ⊕ ↥S)) ((G.at_pair d.val).trans e)⟩
  · have a : G.startAt d.val = x := by simpa [Inc,subdivide,partStart,partFinish,eq_comm] using k
    have b := Sym2.eq_iff.mp ((G.at_pair d.val).trans e)
    have c : G.finishAt d.val = v := b.elim And.right (fun t => (n (a.symm.trans t.1)).elim)
    exact ⟨.inr d,(if_pos a).trans c,by change s((Sum.inl (G.startAt d.val) : V ⊕ ↥S),Sum.inr d) = _;rw [a]⟩
  have a : G.finishAt d.val = x := by simpa [Inc,subdivide,partStart,partFinish,eq_comm] using k
  have b := Sym2.eq_iff.mp ((G.at_pair d.val).trans e)
  have c : G.startAt d.val = v := b.elim (fun t => (n (a.symm.trans t.2)).elim) And.left
  refine ⟨.inr d,?_,?_⟩
  · exact (if_neg (show G.startAt d.val ≠ x from c.symm ▸ n.symm)).trans c
  change s((Sum.inr d : V ⊕ ↥S),Sum.inl (G.finishAt d.val)) = _
  rw [a,Sym2.eq_swap]

variable {G}
theorem FourPorts.split (h : G.FourPorts) (s : G.Simple) (D : Set E) :
    (G.subdivide D).FourPorts := by
  rintro (u|v) f p
  · let g : Fin 4 ↪ E := ⟨fun i => Pieces.original (f i),fun i j l =>
      f.injective (piece_inj s D u _ _ (p i) (p j) l)⟩
    obtain ⟨A,n,j,m,a⟩ := h u g (fun i => G.original_inc D u _ (p i))
    let φ := G.collapseFrom D u
    refine ⟨fun i => φ ⁻¹' A i,n,fun i => Joined.preimage φ (G.collapse_fiber D u)
      (G.collapse_adj D u) (j i),?_,?_⟩
    · intro i
      obtain ⟨w,l,t⟩ := m i
      obtain ⟨z,b,c⟩ := G.collapse_port D u s (f i) t (p i)
      exact ⟨z,show G.collapseFrom D u z ∈ A i from b.symm ▸ l,c⟩
    intro i k ne
    obtain ⟨d,v,l,w,t,e⟩ := a ne
    obtain ⟨b,c,r,z,y⟩ := G.collapse_adj D u v w e
    exact ⟨d.preimage φ,b,show G.collapseFrom D u b ∈ A i from z.symm ▸ l,c,
      show G.collapseFrom D u c ∈ A k from y.symm ▸ t,r⟩
  have a := G.mid_inc D v _ (p 0)
  have b := G.mid_inc D v _ (p 1)
  have c := G.mid_inc D v _ (p 2)
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  grind

universe u
theorem Subdivision.ports {A B C D : Type u} {K : UGraph A B} {L : UGraph C D}
    (p : K.Subdivision L) (c : K.Complete) : L.Simple ∧ L.FourPorts := by
  induction p with
  | refl => exact ⟨c.1,c.four_ports⟩
  | split _ S _ ih => exact ⟨subdivide_simple ih.1 S,ih.2.split ih.1 S⟩
  | @iso _ _ _ _ M N _ k ih =>
    obtain ⟨d⟩ := k.symm
    have r : N.Preserves M d.vertex.toEmbedding d.edge.toEmbedding :=
      fun e => (d.map_ends e).symm
    exact ⟨r.simple ih.1,ih.2.iso k.some⟩

end
end Xu.UGraph
