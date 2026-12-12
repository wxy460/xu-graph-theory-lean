import XuGraph.Chapter02.TreeDistances

namespace Xu.UGraph
open Finset
variable {V E W I : Type*} (T : UGraph V E) (H : UGraph W I)

def copy (f : V → W) : Subgraph H.Inc where
  verts := Set.range f
  edges := {i | ∃ x y, T.Adj x y ∧ H.ends i = s(f x,f y)}
  nonempty := by obtain ⟨x⟩ := T.vertices; exact ⟨_,x,rfl⟩
  closed := by
    rintro i v ⟨x,y,_,eq⟩ a
    rw [Inc,eq,Sym2.mem_iff] at a
    exact a.elim (fun h => ⟨x,h.symm⟩) (fun h => ⟨y,h.symm⟩)

theorem restrict_edge {A : Subgraph H.Inc} {u v : A.verts} {e : A.edges} :
    (H.restrict A).ends e = s(u,v) ↔ H.ends e.val = s(u.val,v.val) := by
  rw [← H.restrict_ends A e]
  exact (Sym2.map.injective Subtype.val_injective).eq_iff.symm

theorem iso_copy (s : T.Simple) (t : H.Simple) (f : V → W) (inj : Function.Injective f)
    (adj : ∀ x y, T.Adj x y → H.Adj (f x) (f y)) : T.Isomorphic (H.restrict (T.copy H f)) := by
  apply (iso_iff s.2 (H.simple_restrict t _).2).mpr
  refine ⟨Equiv.ofInjective f inj,fun x y => ?_⟩
  constructor
  · intro b
    obtain ⟨i,e⟩ := adj x y b
    exact ⟨⟨i,x,y,b,e⟩,H.restrict_edge.mpr e⟩
  rintro ⟨i,e⟩
  obtain ⟨a,b,m,h⟩ := i.property
  have eq : s(f a,f b) = s(f x,f y) := h.symm.trans (H.restrict_edge.mp e)
  rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨u,v⟩
  · rwa [← inj u,← inj v]
  rw [← inj v,← inj u]
  exact T.adj_symm m

theorem thin_vertex (h : T.Forest) (S : Set V) (ne : S.Nonempty) [Finite V] :
    ∃ x ∈ S, ∀ u ∈ S, ∀ v ∈ S, T.Adj x u → T.Adj x v → u = v := by
  let A := Subgraph.induced T.Inc S ne
  let G := T.restrict A
  letI := Fintype.ofFinite A.verts
  obtain ⟨x,y,p,m⟩ := Chain.maximum G.vertices G.step
  have forest := T.forest_restrict h A
  refine ⟨x.val,x.property,?_⟩
  intro u a v b first second
  let l : A.verts := ⟨u,a⟩
  let r : A.verts := ⟨v,b⟩
  obtain ⟨i,c⟩ := T.full_adj A (fun _ u => u) x l first
  obtain ⟨j,d⟩ := T.full_adj A (fun _ u => u) x r second
  obtain rfl := Option.some.inj ((G.first_neighbor forest p m c).symm.trans
    (G.first_neighbor forest p m d))
  have e : l = r := by
    rcases Sym2.eq_iff.mp (c.symm.trans d) with ⟨_,e⟩|⟨k,t⟩
    · exact e
    exact t.trans k
  exact congrArg Subtype.val e

variable [Fintype V] [Fintype W] [Fintype I] [DecidableEq W]

theorem forest_embedding (h : T.Forest) (s : H.Simple) (size : T.order ≤ H.minDegree + 1)
    (S : Finset V) : ∃ f : V → W, Set.InjOn f ↑S ∧
      ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → H.Adj (f x) (f y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨w⟩ := H.vertices
    by_cases ne : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => w,by simp⟩
    obtain ⟨x,m,thin⟩ := T.thin_vertex h (↑S) ne
    let R := S.erase x
    obtain ⟨f,i,a⟩ := ih R (erase_ssubset m)
    have unused (y) (n : y ∈ R) : ∃ z ∉ R.image f, H.Adj (f y) z := by
      have count : (R.image f).card ≤ (H.lastSet (f y)).card := by
        rw [H.lastSet_card s]
        have lt : R.card < T.order := lt_of_lt_of_le (card_lt_card (erase_ssubset m))
          (card_le_univ S)
        have le : H.minDegree ≤ H.degree (f y) := inf'_le _ (mem_univ _)
        exact card_image_le.trans (by omega)
      have miss : f y ∉ H.lastSet (f y) := by
        intro b
        obtain ⟨j,r⟩ := (mem_filter.mp b).2
        exact s.1 j (by rw [Loop,r];rfl)
      have ns : ¬ H.lastSet (f y) ⊆ R.image f := fun sub =>
        miss (by rw [eq_of_subset_of_card_le sub count];exact mem_image_of_mem _ n)
      obtain ⟨z,v,u⟩ := not_subset.mp ns
      exact ⟨z,u,(mem_filter.mp v).2⟩
    have free : ∃ z ∉ R.image f, ∀ y ∈ R, T.Adj x y → H.Adj z (f y) := by
      by_cases adj : ∃ y ∈ R, T.Adj x y
      · obtain ⟨y,n,b⟩ := adj
        obtain ⟨z,u,k⟩ := unused y n
        refine ⟨z,u,fun v l t => ?_⟩
        rw [thin v (mem_of_mem_erase l) y (mem_of_mem_erase n) t b]
        exact H.adj_symm k
      push Not at adj
      by_cases non : R.Nonempty
      · obtain ⟨y,n⟩ := non
        obtain ⟨z,u,_⟩ := unused y n
        exact ⟨z,u,fun v l t => (adj v l t).elim⟩
      exact ⟨w,by simp [not_nonempty_iff_eq_empty.mp non]⟩
    obtain ⟨z,out,ext⟩ := free
    let g := Function.update f x z
    have same (v) (n : v ≠ x) : g v = f v := Function.update_of_ne n _ _
    have atx : g x = z := Function.update_self ..
    have sep (v) (l : v ∈ S) (n : v ≠ x) : g v ≠ g x := by
      rw [same _ n,atx]
      exact fun e => out (mem_image.mpr ⟨v,mem_erase.mpr ⟨n,l⟩,e⟩)
    refine ⟨g,?_,?_⟩
    · intro v l u k eq
      by_cases e : v = x
      · subst v
        exact by_contra fun n => sep u k (Ne.symm n) eq.symm
      by_cases b : u = x
      · subst u;exact (sep v l e eq).elim
      rw [same v e,same u b] at eq
      exact i (mem_erase.mpr ⟨e,l⟩) (mem_erase.mpr ⟨b,k⟩) eq
    intro v l u k b
    by_cases e : v = x
    · subst v
      have n : u ≠ x := by
        rintro rfl
        obtain ⟨j,t⟩ := b
        exact (T.forest_simple h).1 j (by rw [Loop,t];rfl)
      rw [atx,same u n]
      exact ext u (mem_erase.mpr ⟨n,k⟩) b
    rw [same v e]
    by_cases r : u = x
    · subst u
      rw [atx]
      exact H.adj_symm (ext v (mem_erase.mpr ⟨e,l⟩) (T.adj_symm b))
    rw [same u r]
    exact a _ (mem_erase.mpr ⟨e,l⟩) _ (mem_erase.mpr ⟨r,k⟩) b

theorem contains_tree (t : T.Tree) (s : H.Simple) (le : T.order - 1 ≤ H.minDegree) :
    ∃ A : Subgraph H.Inc, T.Isomorphic (H.restrict A) := by
  obtain ⟨f,i,a⟩ := T.forest_embedding H t.2 s (by omega) univ
  exact ⟨T.copy H f,T.iso_copy H (T.forest_simple t.2) s f
    (fun {_ _} => i (mem_univ _) (mem_univ _)) (fun x y => a x (mem_univ _) y (mem_univ _))⟩

end Xu.UGraph
