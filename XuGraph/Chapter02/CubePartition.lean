import XuGraph.Chapter02.PowerMetric
import XuGraph.Chapter01.BlockSplit

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y : V} {S : Set V}

theorem joined_split_at (j : G.Joined S) (a : x ∈ S) (b : y ∈ S) (xy : x ≠ y) :
    ∃ A : Set V, A ⊆ S ∧ x ∈ A ∧ y ∉ A ∧ G.Joined A ∧ G.Joined (S \ A) ∧
      ∃ z ∈ A, G.Adj z y := by
  let T := S \ {y}
  let A := {u | u ∈ T ∧ ∀ P, G.StableOn T P → P x → P u}
  have sub : A ⊆ S := fun _ h => h.1.1
  have ax : x ∈ A := ⟨⟨a,xy⟩,fun _ _ p => p⟩
  have by' : y ∉ A := fun h => h.1.2 rfl
  have extend {u v} (l : u ∈ A) (r : v ∈ T) (e : G.Adj u v) : v ∈ A :=
    ⟨r,fun P t px => (t u l.1 v r e).mp (l.2 P t px)⟩
  have edge {u v} (l : u ∈ A) (r : v ∈ S \ A) (e : G.Adj u v) : v = y := by
    by_contra h
    exact r.2 (extend l ⟨r.1,h⟩ e)
  refine ⟨A,sub,ax,by',?_,?_,?_⟩
  · intro P t u l v r pu
    have move {w} (m : w ∈ A) (Q : V → Prop) (st : G.StableOn A Q) (qx : Q x) : Q w := by
      have ok : G.StableOn T (fun z => z ∈ A ∧ Q z) := by
        intro i hi k hk e
        exact ⟨fun h => ⟨extend h.1 hk e,(st _ h.1 _ (extend h.1 hk e) e).mp h.2⟩,
          fun h => ⟨extend h.1 hi (G.adj_symm e),(st _ (extend h.1 hi (G.adj_symm e))
            _ h.1 e).mpr h.2⟩⟩
      exact (m.2 _ ok ⟨ax,qx⟩).2
    apply move r P t
    by_contra nx
    exact (move l (fun z => ¬ P z) (fun i hi k hk e => not_congr (t i hi k hk e)) nx) pu
  · apply G.joined_side (x := y) j Set.diff_subset
    intro u hu v hv nv e
    exact edge (by by_contra h; exact nv ⟨hv,h⟩) hu (G.adj_symm e)
  · by_contra! bad
    have st : G.StableOn S (· ∈ A) := by
      intro u hu v hv e
      constructor
      · intro l
        by_contra h
        exact bad u l ((edge l ⟨hv,h⟩ e) ▸ e)
      intro l
      by_contra h
      exact bad v l ((edge l ⟨hu,h⟩ (G.adj_symm e)) ▸ G.adj_symm e)
    exact by' (j _ st x a y b ax)

theorem near_endpoint (j : G.Joined S) (a : x ∈ S) (b : y ∈ S) :
    ∃ z ∈ S, G.distance y z ≤ 1 ∧ (x = z → ∀ v ∈ S, v = x) := by
  by_cases e : x = y
  · subst y
    by_cases s : ∀ v ∈ S, v = x
    · exact ⟨x,a,by simp [distance,Chain.distance_self],fun _ => s⟩
    push Not at s
    obtain ⟨v,c,n⟩ := s
    obtain ⟨p,nd,sub⟩ := G.joined_walk j a c
    cases p with
    | nil => exact (n rfl).elim
    | @cons u z v i r p =>
      have diff := (List.nodup_cons.mp nd).1
      refine ⟨z,sub _ (List.mem_cons_of_mem _ p.start_mem),
        Chain.distance_one.mpr (.inr ⟨i,r⟩),fun eq => ?_⟩
      exact (diff (eq.symm ▸ p.start_mem)).elim
  exact ⟨y,b,by simp [distance,Chain.distance_self],fun h => (e h).elim⟩

theorem cube_partition [DecidableEq V] (S : Finset V) (j : G.Joined S) (a : x ∈ S) (b : y ∈ S) (ne : x ≠ y) :
    ∃ A B : Finset V, A ⊂ S ∧ B ⊂ S ∧ A ∪ B = S ∧ Disjoint A B ∧
    G.Joined A ∧ G.Joined B ∧ x ∈ A ∧ y ∈ B ∧
    ∃ u ∈ A, ∃ v ∈ B, (G.powerGraph 3).Adj u v ∧
      (x = u → ∀ z ∈ A, z = x) ∧ (v = y → ∀ z ∈ B, z = v) := by
  classical
  obtain ⟨L,sub,l,r,i,k,z,m,e⟩ := G.joined_split_at j a b ne
  have h : y ∈ (S : Set V) \ L := ⟨b,r⟩
  obtain ⟨u,hu,du,su⟩ := G.near_endpoint i l m
  obtain ⟨v,hv,dv,sv⟩ := G.near_endpoint k h h
  let A := S.filter (· ∈ L)
  let B := S.filter (· ∉ L)
  have eq : (A : Set V) = L := by ext w; simp [A]; exact fun h => sub h
  have eq' : (B : Set V) = (S : Set V) \ L := by ext w; simp [B]
  have cross : (G.powerGraph 3).Adj u v := by
    apply G.power_adj.mpr
    refine ⟨fun g => hv.2 (g ▸ hu),?_⟩
    have one : G.distance z y ≤ 1 := Chain.distance_one.mpr (.inr e)
    have two := (Chain.triangle G.step z y v).trans (add_le_add one dv)
    have three := (Chain.triangle G.step u z v).trans
      (add_le_add ((G.distance_symm u z).trans_le du) two)
    simpa using three
  refine ⟨A,B,⟨filter_subset _ _,fun w => r (by rw [← eq];exact w b)⟩,
    ⟨filter_subset _ _,fun w => (mem_filter.mp (w a)).2 l⟩,
    filter_union_filter_not_eq _ _,disjoint_filter_filter_not _ _ _,?_,?_,?_,?_,u,?_,v,?_,cross,?_,?_⟩
  · rwa [eq]
  · rwa [eq']
  · exact mem_filter.mpr ⟨a,l⟩
  · exact mem_filter.mpr ⟨b,r⟩
  · exact mem_filter.mpr ⟨sub hu,hu⟩
  · exact mem_filter.mpr hv
  · exact fun g w n => su g w (mem_filter.mp n).2
  exact fun g w n => (sv g.symm w (mem_filter.mp n)).trans g.symm

end Xu.UGraph
