import XuGraph.Chapter06.Thomassen
import XuGraph.Chapter03.ThreeTerminals

namespace Xu.UGraph
open Set
open scoped Classical
universe u v

namespace Thomassen
variable {V : Type u} {E : Type v} {G : UGraph V E} {r x y z a b : V}
  {L : V → Finset ℕ} {c d : V → ℕ} {S : Set V} {n : ℕ}

def exterior (r a b : V) := {z : V | z ≠ r ∧ z ≠ a} \ {b}

structure Pieces (G : UGraph V E) (r a b : V) (S T : Set V) : Prop where
  left : ∃ w, w ∉ S
  right : ∃ w, w ∉ T
  union : ∀ w, w ∈ S ∨ w ∈ T
  common : ∀ w, w ∈ S ∧ w ∈ T ↔ w = r ∨ w = a ∨ w = b
  edges : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S ∨ u ∈ T ∧ v ∈ T

theorem pieces (h : ¬G.Joined (exterior r a b)) :
    ∃ S T, Pieces G r a b S T := by
  unfold Joined at h
  push Not at h
  obtain ⟨P,k,u,i,v,j,l,m⟩ := h
  let W := exterior r a b
  let A := {w | w ∈ W → P w}
  let B := {w | w ∈ W → ¬P w}
  refine ⟨A,B,⟨v,fun p => m (p j)⟩,⟨u,fun p => p i l⟩,?_,?_,?_⟩
  · intro w
    exact (Classical.em (P w)).imp (fun p _ => p) (fun p _ => p)
  · intro w
    have f : w ∉ W ↔ w = r ∨ w = a ∨ w = b := by simp [W,exterior];tauto
    exact ⟨fun p => f.mp fun q => p.2 q (p.1 q),
      fun d => ⟨fun o => ((f.mpr d) o).elim,fun o => ((f.mpr d) o).elim⟩⟩
  intro w z e
  have q : w ∈ W → z ∈ W → (P w ↔ P z) := fun f g => k w f z g e
  simp only [A,B,mem_setOf_eq]
  tauto

theorem Pieces.swap {T : Set V} (t : Pieces G r a b S T) : Pieces G r a b T S :=
  ⟨t.right,t.left,fun w => (t.union w).symm,fun w => and_comm.trans (t.common w),
    fun _ _ e => (t.edges _ _ e).symm⟩

theorem Pieces.glue {T : Set V} (t : Pieces G r a b S T)
    (p : Fits G r L S c) (q : Fits G r L T d) (a0 : c a = d a) (b0 : c b = d b) :
    ∃ f, Fits G r L univ f := by
  let f (w : V) := if w ∈ S then c w else d w
  have first (w : V) (h : w ∈ S) : f w = c w := if_pos h
  have last (w : V) (h : w ∈ T) (k : w ≠ r) : f w = d w := by
    by_cases i : w ∈ S
    · rw [first w i]
      rcases ((t.common w).mp ⟨i,h⟩).resolve_left k with rfl|rfl <;> assumption
    exact if_neg i
  refine ⟨f,?_,?_⟩
  · intro u _ k
    rcases t.union u with i|i
    · rw [first u i]
      exact p.pick _ i k
    rw [last u i k]
    exact q.pick _ i k
  intro u _ v _ i j e
  rcases t.edges u v e with ⟨g,h⟩|⟨g,h⟩
  · rw [first u g,first v h]
    exact p.proper u g v h i j e
  rw [last u g i,last v h j]
  exact q.proper u g v h i j e

variable [Fintype V] [Fintype E]

theorem Frame.second {T : Set V} (h : Frame G r x y L)
    (s : G.Simple) (p : G.Planar) (ih : Below.{u,v} G.order)
    (ra : G.Adj r a) (rb : G.Adj r b) (ab : G.Adj a b)
    (t : Pieces G r a b S T) (u : x ∈ S) (v : y ∈ S) : ∃ f, Fits G r L univ f := by
  have mr := (t.common r).mpr (.inl rfl)
  have ma := (t.common a).mpr (.inr (.inl rfl))
  have mb := (t.common b).mpr (.inr (.inr rfl))
  have ar := (distinct_adj s ra).symm
  have br := (distinct_adj s rb).symm
  obtain ⟨c,q⟩ := h.inside s p ih mr.1 u v t.left
  let M (w : V) := if w = a ∨ w = b then ({c w} : Finset ℕ) else L w
  have g : Frame G r a b (fun w => if w ∈ T then M w else L w ∪ Finset.range 5) := by
    refine ⟨ra,rb,ab,⟨c a,c b,q.proper _ ma.1 _ mb.1 ar br ab,
      by simp [ma.2,M],by simp [mb.2,M]⟩,?_⟩
    intro w i j k
    by_cases d : w ∈ T
    · have o : w ∉ S := fun t' => ((t.common w).mp ⟨t',d⟩).elim i (fun n => n.elim j k)
      simp only [if_pos d,M,if_neg (not_or.mpr ⟨j,k⟩)]
      exact h.room w i (fun z => o (z.symm ▸ u)) (fun z => o (z.symm ▸ v))
    have r : 5 ≤ (L w ∪ Finset.range 5).card :=
      (Finset.card_range 5).ge.trans (Finset.card_le_card Finset.subset_union_right)
    rw [if_neg d]
    exact ⟨le_trans (by decide) r,fun _ => r⟩
  obtain ⟨d,z⟩ := g.inside s p ih mr.2 ma.2 mb.2 t.right
  have mm (w : V) (m : w ∈ T) (i : w ≠ r) : d w ∈ M w := by
    simpa only [if_pos m] using z.pick w m i
  have eq (w : V) (m : w ∈ T) (i : w ≠ r) (e : w = a ∨ w = b) : c w = d w := by
    have l := mm w m i
    symm
    simpa only [M,if_pos e,Finset.mem_singleton] using l
  refine t.glue q ⟨?_,z.proper⟩ (eq a ma.2 ar (.inl rfl)) (eq b mb.2 br (.inr rfl))
  intro w m i
  by_cases e : w = a ∨ w = b
  · rw [← eq w m i e]
    exact q.pick w ((t.common w).mpr (.inr e)).1 i
  simpa only [M,if_neg e] using mm w m i

theorem Frame.separated (h : Frame G r x y L)
    (s : G.Simple) (p : G.Planar) (ih : Below.{u,v} G.order)
    (ra : G.Adj r a) (rb : G.Adj r b) (ab : G.Adj a b)
    (o : ¬G.Joined (exterior r a b)) : ∃ c, Fits G r L univ c := by
  obtain ⟨S,T,t⟩ := pieces o
  rcases t.edges _ _ h.xy with i|i
  · exact h.second s p ih ra rb ab t i.1 i.2
  exact h.second s p ih ra rb ab t.swap i.1 i.2

theorem Frame.ear (h : Frame G r x y L) (m : G.MaximalPlanar) (n : 4 ≤ G.order)
    (ih : Below.{u,v} G.order) (bad : ¬∃ c, Fits G r L univ c) :
    ∃ z b, z ≠ y ∧ Fary.Ear G r z x b := by
  obtain ⟨a,c,d,i,j,k,l⟩ := two_common m n h.rx
  have u : ∃ z, z ≠ y ∧ G.Adj r z ∧ G.Adj z x := by
    by_cases q : a = y
    · exact ⟨c,q ▸ d.symm,k,G.adj_symm l⟩
    exact ⟨a,q,i,G.adj_symm j⟩
  obtain ⟨z,e,v,w⟩ := u
  obtain ⟨f,g,p,q,s,t,o⟩ := two_common m n v
  have a : ∃ b, x ≠ b ∧ G.Adj r b ∧ G.Adj z b := by
    by_cases d : x = f
    · exact ⟨g,d.symm ▸ p,t,o⟩
    exact ⟨f,d,q,s⟩
  obtain ⟨b,d,rb,zb⟩ := a
  refine ⟨z,b,e,v,h.rx,rb,w,zb,d,?_⟩
  intro y ry zy
  by_contra! no
  let T := {a : V | a ≠ r ∧ a ≠ z}
  have mem (a : V) (i : G.Adj r a) (j : G.Adj z a) : a ∈ T :=
    ⟨(distinct_adj m.1 i).symm,(distinct_adj m.1 j).symm⟩
  have conn (a : V) (i : G.Adj r a) (j : G.Adj z a) : G.Joined (exterior r z a) :=
    by_contra fun f => bad (h.separated m.1 m.2.1 ih v i j f)
  exact m.2.1.no_wagner.separate_neighbors (T := T) (fun i => i.1 rfl) (fun i => i.2 rfl)
    (distinct_adj m.1 v) v (mem x h.rx w) (mem b rb zb) (mem y ry zy)
    d no.1.symm no.2.symm
    (by rintro _ (rfl|rfl|rfl);exact ⟨h.rx,w⟩;exact ⟨rb,zb⟩;exact ⟨ry,zy⟩)
    ⟨conn _ h.rx w,conn _ rb zb,conn _ ry zy⟩

end Thomassen

end Xu.UGraph
