import XuGraph.Chapter03.JoinDrawings
import XuGraph.Chapter01.EndBlock

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {A B S : Set V}

theorem inside_iff (G : UGraph V E) (S : Set V) (e : E) :
    G.inside S e ↔ G.startAt e ∈ S ∧ G.finishAt e ∈ S := by
  refine ⟨fun h => ⟨h.left,h.right⟩,fun h x i => ?_⟩
  rw [Inc,← G.at_pair,Sym2.mem_iff] at i
  exact i.elim (fun b => b.symm ▸ h.1) (fun b => b.symm ▸ h.2)

theorem separate_pieces (h : ¬G.Joined S) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ A ⊂ S ∧ B ⊂ S ∧ A ∪ B = S ∧
      (A ∩ B).Subsingleton ∧ ∀ e, G.inside S e → G.inside A e ∨ G.inside B e := by
  unfold Joined at h
  push Not at h
  obtain ⟨P,k,u,m,v,n,a,b⟩ := h
  let A := {x | x ∈ S ∧ P x}
  let B := {x | x ∈ S ∧ ¬P x}
  refine ⟨A,B,⟨u,m,a⟩,⟨v,n,b⟩,⟨fun _ t => t.1,fun l => b (l n).2⟩,
    ⟨fun _ t => t.1,fun l => (l m).2 a⟩,?_,?_,?_⟩
  · ext x;by_cases p : P x <;> simp [A,B,p]
  · exact fun _ l => (l.2.2 l.1.2).elim
  intro e i
  have eq := k _ i.left _ i.right ⟨e,(G.at_pair e).symm⟩
  by_cases z : P (G.startAt e)
  · exact .inl ((G.inside_iff A e).mpr ⟨⟨i.left,z⟩,i.right,eq.mp z⟩)
  exact .inr ((G.inside_iff B e).mpr ⟨⟨i.left,z⟩,i.right,mt eq.mpr z⟩)

theorem separate_at_cut (h : G.Joined S) (n : S.Nonempty) (r : ¬G.Robust S) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ A ⊂ S ∧ B ⊂ S ∧ A ∪ B = S ∧
      (A ∩ B).Subsingleton ∧ ∀ e, G.inside S e → G.inside A e ∨ G.inside B e := by
  obtain ⟨A,B,x,_,_,l,t,u,m,q⟩ := G.split_joined h n r
  have a : x ∈ A ∩ B := m.symm ▸ mem_singleton x
  refine ⟨A,B,⟨x,a.1⟩,⟨x,a.2⟩,l,t,u,by rw [m];exact subsingleton_singleton,?_⟩
  intro e i
  have k : ({G.startAt e,G.finishAt e} : Set V) ⊆ S :=
    insert_subset i.left (singleton_subset_iff.mpr i.right)
  have w := q _ k (G.robust_pair ⟨e,(G.at_pair e).symm⟩)
  simp only [inside_iff,insert_subset_iff,singleton_subset_iff] at w ⊢
  exact w

variable [Finite V] [Finite E]

theorem planarOn_of_robust (G : UGraph V E) (S : Set V) (n : S.Nonempty)
    (p : ∀ T ⊆ S, G.Robust T → G.PlanarOn T) : G.PlanarOn S := by
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf with
  | h S ih =>
    by_cases r : G.Robust S
    · exact p S Subset.rfl r
    obtain ⟨A,B,a,b,l,t,u,m,q⟩ := (em (G.Joined S)).elim
      (fun h => separate_at_cut h n r) (fun h => separate_pieces h)
    have x := ih A (ncard_lt_ncard l) a (fun T g => p T (g.trans l.1))
    have y := ih B (ncard_lt_ncard t) b (fun T g => p T (g.trans t.1))
    rw [← u] at q ⊢
    exact x.join y a b m q

theorem planar_iff_blocks (G : UGraph V E) :
    G.Planar ↔ ∀ H : Subgraph G.Inc, G.IsBlock H → (G.restrict H).Planar := by
  refine ⟨fun p H _ => p.restrict H,fun k => PlanarOn.whole ?_⟩
  apply G.planarOn_of_robust univ ⟨G.vertices.some,trivial⟩
  intro S _ r
  let C : Set (Set V) := {T | S ⊆ T ∧ G.Robust T}
  obtain ⟨T,⟨s,t⟩,m⟩ := (Set.toFinite C).exists_maximal ⟨S,Subset.rfl,r⟩
  let H := Subgraph.induced G.Inc T t.1
  have a : G.Full H := fun _ b => b
  have b : G.IsBlock H := (G.isBlock_iff _).mpr
    ⟨a,subset_univ _,t,fun _ _ g l => m ⟨s.trans l,g⟩ l⟩
  exact (planarOn_of_full H a (k H b)).mono s

theorem planar_iff_components (G : UGraph V E) :
    G.Planar ↔ ∀ x, (G.restrict (G.component x)).Planar := by
  refine ⟨fun p x => p.restrict _,fun k => PlanarOn.whole ?_⟩
  apply G.planarOn_of_robust univ ⟨G.vertices.some,trivial⟩
  intro S _ r
  obtain ⟨x,a⟩ := r.1
  apply (planarOn_of_full (G.component x) (fun _ h => h) (k x)).mono
  intro y b
  exact Quotient.exact (Eq.symm (G.joined_in_fiber r.2.1 x a b))

def MinimalNonplanar (G : UGraph V E) :=
  G.Nonplanar ∧ ∀ H : Subgraph G.Inc, H.Proper → (G.restrict H).Planar

theorem MinimalNonplanar.robust (h : G.MinimalNonplanar) : G.Robust univ := by
  by_contra n
  apply h.1
  apply G.planar_iff_blocks.mpr
  intro H b
  apply h.2 H
  left
  intro e
  exact n (e ▸ (G.robust_of_block H b.1))

theorem MinimalNonplanar.block (h : G.MinimalNonplanar) : G.Block := by
  have r := h.robust
  have c : G.Connected := G.reach_of_joined (S := univ) id G.Adj (fun _ => trivial)
    (fun v _ => ⟨v,rfl⟩) Function.injective_id (fun _ _ e => e) r.2.1
  refine ⟨c,fun x => (G.after_all c x).mpr ?_⟩
  exact G.reach_of_joined (S := univ \ {x}) (fun y : {v : V // v ≠ x} => y.val)
    (fun u v => G.Adj u.val v.val) (fun y => ⟨trivial,y.property⟩)
    (fun v a => ⟨⟨v,a.2⟩,rfl⟩) Subtype.val_injective (fun _ _ t => t) (r.2.2 x)

theorem MinimalNonplanar.no_cut_vertex (h : G.MinimalNonplanar) (x : V) :
    ¬G.CutVertex x := h.block.2 x

end Xu.UGraph
