import XuGraph.Chapter01.BlockCount
import XuGraph.Chapter01.Rotation

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y : V} {S A B : Set V}

theorem robust_pair (h : G.Adj x y) : G.Robust {x,y} := by
  have all (T : Set V) (sub : T ⊆ {x,y}) : G.Joined T := by
    intro P st u hu v hv pu
    have a := sub hu
    have b := sub hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact pu
    · exact (st _ hu _ hv h).mp pu
    · exact (st _ hu _ hv (G.adj_symm h)).mp pu
    exact pu
  exact ⟨⟨x,.inl rfl⟩,all _ Set.Subset.rfl,fun _ => all _ Set.diff_subset⟩

def AttachedAt (S : Set V) (x : V) := x ∈ S ∧ (∃ y ∈ S, y ≠ x) ∧
  ∀ u ∈ S, u ≠ x → ∀ v, G.Adj u v → v ∈ S

theorem attached_side (h : G.AttachedAt S x) (L : A ⊂ S) (R : B ⊂ S)
    (union : A ∪ B = S) (meet : A ∩ B = {y})
    (sides : ∀ T ⊆ S, G.Robust T → T ⊆ A ∨ T ⊆ B)
    (hx : x ∈ B) : G.AttachedAt A y := by
  have both : y ∈ A ∩ B := by rw [meet];exact rfl
  obtain ⟨z,hz,out⟩ := Set.exists_of_ssubset R
  have az : z ∈ A := (show z ∈ A ∪ B from union.symm ▸ hz).resolve_right out
  refine ⟨both.1,⟨z,az,fun e => out (e.symm ▸ both.2)⟩,?_⟩
  intro u hu ne v a
  have leave : u ∉ B := fun m => ne (show u ∈ ({y} : Set V) from meet ▸
    (show u ∈ A ∩ B from ⟨hu,m⟩))
  have hv := h.2.2 u (L.1 hu) (fun eq => leave (eq.symm ▸ hx)) v a
  have sub : ({u,v} : Set V) ⊆ S := Set.insert_subset (L.1 hu) (Set.singleton_subset_iff.mpr hv)
  exact ((sides _ sub (G.robust_pair a)).resolve_right
    (fun m => leave (m (.inl rfl)))) (.inr rfl)

theorem attached_maximal (h : G.AttachedAt S x) (rob : G.Robust S) : G.MaximalIn Set.univ S := by
  obtain ⟨y,hy,ne⟩ := h.2.1
  refine ⟨Set.subset_univ _,rob,?_⟩
  intro T _ rt sub v hv
  by_cases eq : v = x
  · exact eq.symm ▸ h.1
  refine rt.2.2 x (fun z => z ∈ S) ?_ y ⟨sub hy,ne⟩ v ⟨hv,eq⟩ hy
  intro a ha b hb adj
  exact ⟨fun m => h.2.2 a m ha.2 b adj,fun m => h.2.2 b m hb.2 a (G.adj_symm adj)⟩

variable [Fintype V]

theorem attached_block (S : Set V) (j : G.Joined S) (x : V) (h : G.AttachedAt S x) :
    ∃ A : Set V, ∃ y, G.AttachedAt A y ∧ G.MaximalIn Set.univ A := by
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf generalizing x with
  | h S ih =>
    by_cases rob : G.Robust S
    · exact ⟨S,x,h,G.attached_maximal h rob⟩
    obtain ⟨A,B,y,ja,jb,ls,rs,union,meet,sides⟩ := G.split_joined j ⟨x,h.1⟩ rob
    rcases (show x ∈ A ∪ B from union.symm ▸ h.1) with l|r
    · exact ih B (Set.ncard_lt_ncard rs) jb y
        (G.attached_side h rs ls ((Set.union_comm B A).trans union)
          ((Set.inter_comm B A).trans meet) (fun T sub rt => (sides T sub rt).symm) l)
    exact ih A (Set.ncard_lt_ncard ls) ja y (G.attached_side h ls rs union meet sides r)

variable [Fintype E] [DecidableEq V]

theorem end_block (s : G.Simple) (d : 2 ≤ G.minDegree) :
    ∃ B : Subgraph G.Inc, G.IsBlock B ∧ 3 ≤ B.verts.ncard ∧
      ∃ x ∈ B.verts, ∀ u ∈ B.verts, ∀ v ∉ B.verts, G.Adj u v → u = x := by
  classical
  have many (v : V) : 2 ≤ #(G.lastSet v) := by
    rw [G.lastSet_card s]
    exact d.trans (inf'_le G.degree (mem_univ _))
  have no (v : V) : v ∉ G.lastSet v :=
    fun m => (G.toSimpleGraph s).loopless.irrefl v (mem_filter.mp m).2
  obtain ⟨a⟩ := G.vertices
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (many a))
  let q := Quotient.mk G.related a
  have neighbor : G.Adj a b := (mem_filter.mp hb).2
  have h : G.AttachedAt (G.fiber q) a := by
    refine ⟨rfl,⟨b,Quotient.sound (s := G.related) (.single (G.adj_symm neighbor)),
      fun eq => no a (eq ▸ hb)⟩,?_⟩
    intro u hu _ v adj
    exact (Quotient.sound (s := G.related) (Relation.ReflTransGen.single (G.adj_symm adj))).trans hu
  obtain ⟨A,x,ha,mx⟩ := G.attached_block _ (G.fiber_joined q) a h
  let B := Subgraph.induced G.Inc A mx.2.1.1
  refine ⟨B,(G.isBlock_iff B).mpr ⟨fun _ k => k,mx⟩,?_,x,ha.1,?_⟩
  · obtain ⟨y,hy,ne⟩ := ha.2.1
    have sub : (↑(insert y (G.lastSet y)) : Set V) ⊆ A := by
      intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact hy
      exact ha.2.2 y hy ne z (mem_filter.mp m).2
    have c := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset,card_insert_of_notMem (no y)] at c
    exact (Nat.succ_le_succ (many y)).trans c
  intro u hu v hv adj
  exact by_contra fun ne => hv (ha.2.2 u hu ne v adj)

end Xu.UGraph
