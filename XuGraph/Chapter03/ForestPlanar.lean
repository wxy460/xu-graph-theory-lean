import XuGraph.Chapter03.SmallPlanar
import XuGraph.Chapter02.ForestComponents

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {S : Set V} {x y z : V} {e : E}

theorem cut_avoiding_reach (h : G.cut S = {e}) (i : G.Inc e x)
    (p : y ≠ x) (q : z ≠ x) (r : (G.withoutVertex x).r ⟨y,p⟩ ⟨z,q⟩) :
    y ∈ S ↔ z ∈ S := by
  suffices ∀ u v : {a // a ≠ x}, (G.withoutVertex x).r u v → (u.val ∈ S ↔ v.val ∈ S) from
    this _ _ r
  intro u v path
  change Relation.ReflTransGen (fun a b : {t // t ≠ x} => G.Adj a.val b.val) u v at path
  induction path with
  | refl => rfl
  | @tail a b _ step ih =>
    apply ih.trans
    obtain ⟨f,k⟩ := step
    by_contra n
    have m := (G.sides k).mpr n
    rw [h,mem_singleton_iff] at m
    subst f
    rw [Inc,k,Sym2.mem_iff] at i
    exact i.elim (fun l => a.property l.symm) (fun l => b.property l.symm)

theorem Block.two_of_essential [Finite V] (b : G.Block) (a : G.Essential e)
    (k : G.ends e = s(x,y)) (z : V) : z = x ∨ z = y := by
  obtain ⟨S,h⟩ := a
  have t := (G.sides (S := S) k).mp (by rw [h];exact rfl)
  have n : x ≠ y := by rintro rfl;exact t Iff.rfl
  by_contra! m
  have r := (G.after_all b.1 x).mp (b.2 x)
  have u := (G.after_all b.1 y).mp (b.2 y)
  have p := cut_avoiding_reach h (x := x) (by rw [Inc,k];simp)
    n.symm m.1 (r _ _)
  have q := cut_avoiding_reach h (x := y) (by rw [Inc,k];simp)
    n m.2 (u _ _)
  exact t (q.trans p.symm)

theorem Block.forest_order [Fintype V] (b : G.Block) (a : G.Forest) : G.order ≤ 2 := by
  classical
  rcases subsingleton_or_nontrivial V with h|h
  · exact Fintype.card_le_one_iff_subsingleton.mpr h |>.trans (by decide)
  obtain ⟨x,y,n⟩ := exists_pair_ne V
  obtain ⟨e,u,_,v,_,k⟩ := G.connected_iff_cut.mp b.1 {x} (singleton_nonempty _) ⟨y,n.symm⟩
  have sub : (univ : Set V) ⊆ {u,v} := fun z _ =>
    b.two_of_essential (G.forest_iff_essential.mp a e) k z
  have t : (univ : Set V).ncard ≤ 2 := (ncard_le_ncard sub).trans
    ((ncard_insert_le u {v}).trans (by simp))
  simpa [order,Nat.card_eq_fintype_card] using t

theorem forest_planar [Finite V] [Finite E] (a : G.Forest) : G.Planar := by
  classical
  apply G.planar_iff_blocks.mpr
  intro H b
  letI := Fintype.ofFinite H.verts
  letI := Fintype.ofFinite H.edges
  exact planar_small_order ((b.1.forest_order (G.forest_restrict a H)).trans_lt (by decide))

theorem tree_planar [Finite V] [Finite E] (a : G.Tree) : G.Planar := forest_planar a.2

end Xu.UGraph
